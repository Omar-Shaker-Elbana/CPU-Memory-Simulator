/*
 * INCS102 - CPU Scheduling and Memory Management Simulator
 *
 * Compile: gcc simulator.c -o simulator
 * Run:     ./simulator config.txt processes.txt output_log.txt
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>

enum { A_FCFS, A_SJF, A_SRT, A_PRIO, A_PPRIO, A_RR };
enum { L_NONE = -1, L_RESIDENT = 0, L_HOLE = 1, L_VICTIM = 2 };

//Defining a datastructure
typedef struct {
    char pid[32];
    int arrival, burst, prio, mem;
    int remaining;
    int start;  /* start address in RAM, -1 when on the backing store */
    int done;
} Proc;

typedef struct {
    int kind;      /* L_NONE, L_RESIDENT, L_HOLE, L_VICTIM */
    int victim;    /* index of the victim (L_VICTIM only)  */
    int newstart;  /* where the incoming process is placed */
} Plan;

static Proc *P = NULL;
static int N = 0;
static int RAM = 0, OSZ = 0, QUANTUM = 1, CSW = 0, RATE = 1, ALG = A_FCFS;
static FILE *out;
static int t = 0;            /* current simulation time */
static int *rq, rq_n = 0;    /* Round Robin ready queue */
static int next_arr = 0;     /* next process (by arrival) not yet queued */
static int *resbuf;          /* scratch: resident processes sorted by address */

static int ceil_div(int a, int b) { return (a + b - 1) / b; }

/* ---------------------------------------------------------------- input */

static void trim(char *s) {
    size_t n = strlen(s);
    while (n > 0 && (s[n - 1] == '\n' || s[n - 1] == '\r' || s[n - 1] == ' ' ||
                     s[n - 1] == '\t'))
        s[--n] = '\0';
}

static int parse_alg(const char *v) {
    char u[64];
    size_t i;
    for (i = 0; v[i] && i < sizeof(u) - 1; i++) u[i] = (char)toupper((unsigned char)v[i]);
    u[i] = '\0';
    if (!strcmp(u, "FCFS")) return A_FCFS;
    if (!strcmp(u, "SJF")) return A_SJF;
    if (!strcmp(u, "SRT")) return A_SRT;
    if (!strcmp(u, "PRIORITY")) return A_PRIO;
    if (!strcmp(u, "PREEMPTIVE_PRIORITY")) return A_PPRIO;
    if (!strcmp(u, "RR")) return A_RR;
    return A_FCFS;
}

static int read_config(const char *path) {
    FILE *f = fopen(path, "r");
    char line[256], key[64], val[64];
    if (!f) return 0;
    while (fgets(line, sizeof(line), f)) {
        char *h = strchr(line, '#');
        if (h) *h = '\0';
        if (sscanf(line, " %63[A-Za-z_] = %63s", key, val) != 2) continue;
        if (!strcmp(key, "RAM_SIZE")) RAM = atoi(val);
        else if (!strcmp(key, "OS_SIZE")) OSZ = atoi(val);
        else if (!strcmp(key, "ALGORITHM")) ALG = parse_alg(val);
        else if (!strcmp(key, "TIME_QUANTUM")) QUANTUM = atoi(val);
        else if (!strcmp(key, "CONTEXT_SWITCH_TIME")) CSW = atoi(val);
        else if (!strcmp(key, "SWAP_RATE")) RATE = atoi(val);
    }
    fclose(f);
    if (QUANTUM < 1) QUANTUM = 1;
    if (RATE < 1) RATE = 1;
    return 1;
}

static int read_processes(const char *path) {
    FILE *f = fopen(path, "r");
    char line[256], pid[32];
    int a, b, pr, m, first = 1, cap = 16;
    if (!f) return 0;
    P = (Proc *)malloc(sizeof(Proc) * cap);
    while (fgets(line, sizeof(line), f)) {
        trim(line);
        if (line[0] == '\0') continue;
        if (first) {
            first = 0;
            if (!strncmp(line, "PID", 3)) continue; /* header line */
        }
        if (sscanf(line, "%31s %d %d %d %d", pid, &a, &b, &pr, &m) != 5) continue;
        if (N == cap) {
            cap *= 2;
            P = (Proc *)realloc(P, sizeof(Proc) * cap);
        }
        strcpy(P[N].pid, pid);
        P[N].arrival = a;
        P[N].burst = b;
        P[N].prio = pr;
        P[N].mem = m;
        P[N].remaining = b;
        P[N].start = -1;
        P[N].done = 0;
        N++;
    }
    fclose(f);
    /* stable sort by arrival (input is already sorted, this is a safeguard) */
    for (int i = 1; i < N; i++) {
        Proc x = P[i];
        int j = i - 1;
        while (j >= 0 && P[j].arrival > x.arrival) {
            P[j + 1] = P[j];
            j--;
        }
        P[j + 1] = x;
    }
    return 1;
}

/* --------------------------------------------------------------- memory */

/* residents (in RAM, not terminated) sorted by start address */
static int get_residents(int *idx) {
    int n = 0;
    for (int i = 0; i < N; i++)
        if (!P[i].done && P[i].start >= 0) idx[n++] = i;
    for (int i = 1; i < n; i++) {
        int x = idx[i], j = i - 1;
        while (j >= 0 && P[idx[j]].start > P[x].start) {
            idx[j + 1] = idx[j];
            j--;
        }
        idx[j + 1] = x;
    }
    return n;
}

static Plan plan_load(int p) {
    Plan pl = {L_NONE, -1, -1};
    int n, cursor;
    if (P[p].start >= 0) {
        pl.kind = L_RESIDENT;
        return pl;
    }
    n = get_residents(resbuf);
    cursor = OSZ;
    /* first fit */
    for (int k = 0; k < n; k++) {
        int r = resbuf[k];
        if (P[r].start - cursor >= P[p].mem) {
            pl.kind = L_HOLE;
            pl.newstart = cursor;
            return pl;
        }
        cursor = P[r].start + P[r].mem;
    }
    if (RAM - cursor >= P[p].mem) {
        pl.kind = L_HOLE;
        pl.newstart = cursor;
        return pl;
    }
    /* single-victim swap */
    {
        int best = -1, bsize = 0, badj = 0, bstart = 0, bnew = 0;
        for (int k = 0; k < n; k++) {
            int r = resbuf[k];
            int lstart = (k == 0) ? OSZ : P[resbuf[k - 1]].start + P[resbuf[k - 1]].mem;
            int rend = (k == n - 1) ? RAM : P[resbuf[k + 1]].start;
            int left = P[r].start - lstart;
            int right = rend - (P[r].start + P[r].mem);
            int merged = left + P[r].mem + right;
            int adj = left + right;
            int better;
            if (merged < P[p].mem) continue;
            if (best < 0) better = 1;
            else if (P[r].mem != bsize) better = P[r].mem < bsize;
            else if (adj != badj) better = adj > badj;
            else better = P[r].start < bstart;
            if (better) {
                best = r;
                bsize = P[r].mem;
                badj = adj;
                bstart = P[r].start;
                bnew = lstart;
            }
        }
        if (best >= 0) {
            pl.kind = L_VICTIM;
            pl.victim = best;
            pl.newstart = bnew;
        }
    }
    return pl;
}

static void print_memory_map(int sel) {
    int n = get_residents(resbuf), cursor = OSZ, any = 0;
    fprintf(out, "T%d: Memory map before %s executes\n", t, P[sel].pid);
    fprintf(out, "    [0-%d] OS %d KB\n", OSZ, OSZ);
    for (int k = 0; k < n; k++) {
        int r = resbuf[k];
        if (P[r].start > cursor)
            fprintf(out, "    [%d-%d] Hole %d KB\n", cursor, P[r].start, P[r].start - cursor);
        fprintf(out, "    [%d-%d] %s %d KB\n", P[r].start, P[r].start + P[r].mem, P[r].pid,
                P[r].mem);
        cursor = P[r].start + P[r].mem;
    }
    if (cursor < RAM) fprintf(out, "    [%d-%d] Hole %d KB\n", cursor, RAM, RAM - cursor);
    fprintf(out, "    Backing store:");
    for (int i = 0; i < N; i++) {
        if (P[i].done || P[i].arrival > t || P[i].start >= 0) continue;
        fprintf(out, "%s %s %d KB", any ? "," : "", P[i].pid, P[i].mem);
        any = 1;
    }
    if (!any) fprintf(out, " empty");
    fprintf(out, "\n");
}

static void do_swap(int p, Plan pl) {
    if (pl.kind == L_HOLE) {
        int dur = ceil_div(P[p].mem, RATE);
        fprintf(out, "T%d to T%d: CPU idle, swap in %s (%d KB) to [%d-%d]\n", t, t + dur,
                P[p].pid, P[p].mem, pl.newstart, pl.newstart + P[p].mem);
        t += dur;
        P[p].start = pl.newstart;
    } else if (pl.kind == L_VICTIM) {
        int v = pl.victim;
        int dur = ceil_div(P[v].mem + P[p].mem, RATE);
        fprintf(out,
                "T%d to T%d: CPU idle, swap out %s (%d KB) from [%d-%d], swap in %s (%d KB) "
                "to [%d-%d]\n",
                t, t + dur, P[v].pid, P[v].mem, P[v].start, P[v].start + P[v].mem, P[p].pid,
                P[p].mem, pl.newstart, pl.newstart + P[p].mem);
        t += dur;
        P[v].start = -1;
        P[p].start = pl.newstart;
    }
}

static void terminate(int p) {
    int s = P[p].start, e = P[p].start + P[p].mem;
    int lb = OSZ, rb = RAM;
    P[p].done = 1;
    P[p].start = -1;
    for (int i = 0; i < N; i++) {
        if (P[i].done || P[i].start < 0) continue;
        if (P[i].start + P[i].mem <= s && P[i].start + P[i].mem > lb) lb = P[i].start + P[i].mem;
        if (P[i].start >= e && P[i].start < rb) rb = P[i].start;
    }
    fprintf(out, "T%d: %s terminated, [%d-%d] freed, hole is now [%d-%d]\n", t, P[p].pid, s, e,
            lb, rb);
}

/* ------------------------------------------------------------ scheduling */

static int key(int i) {
    switch (ALG) {
        case A_SJF: return P[i].burst;
        case A_SRT: return P[i].remaining;
        case A_PRIO:
        case A_PPRIO: return P[i].prio;
        default: return P[i].arrival;
    }
}

static int better(int a, int b) {
    int ka = key(a), kb = key(b);
    if (ka != kb) return ka < kb;
    return P[a].arrival < P[b].arrival;
}

static int pick_best(const char *tried) {
    int best = -1;
    for (int i = 0; i < N; i++) {
        if (P[i].done || P[i].arrival > t || tried[i]) continue;
        if (best < 0 || better(i, best)) best = i;
    }
    return best;
}

static void admit(int strict) {
    while (next_arr < N &&
           (strict ? P[next_arr].arrival < t : P[next_arr].arrival <= t))
        rq[rq_n++] = next_arr++;
}

int main(int argc, char **argv) {
    int done_count = 0, last_proc = -1, exec_total = 0, last_term = 0;
    char *tried;

    if (argc != 4) {
        fprintf(stderr, "Usage: %s config.txt processes.txt output_log.txt\n", argv[0]);
        return 1;
    }
    if (!read_config(argv[1])) {
        fprintf(stderr, "Cannot open %s\n", argv[1]);
        return 1;
    }
    if (!read_processes(argv[2])) {
        fprintf(stderr, "Cannot open %s\n", argv[2]);
        return 1;
    }
    out = fopen(argv[3], "w");
    if (!out) {
        fprintf(stderr, "Cannot open %s\n", argv[3]);
        return 1;
    }

    rq = (int *)malloc(sizeof(int) * (N + 1));
    resbuf = (int *)malloc(sizeof(int) * (N + 1));
    tried = (char *)calloc(N + 1, 1);

    while (done_count < N) {
        int sel = -1, qpos = -1, p_kind;
        Plan plan = {L_NONE, -1, -1};

        if (ALG == A_RR) admit(0);

        /* choose the next process, skipping those that cannot be loaded */
        if (ALG == A_RR) {
            for (int k = 0; k < rq_n; k++) {
                int c = rq[k];
                Plan pl = plan_load(c);
                if (pl.kind == L_NONE) {
                    fprintf(out, "T%d: %s cannot be loaded, not enough memory, skipped\n", t,
                            P[c].pid);
                    continue;
                }
                sel = c;
                qpos = k;
                plan = pl;
                break;
            }
        } else {
            memset(tried, 0, N + 1);
            for (;;) {
                int c = pick_best(tried);
                Plan pl;
                if (c < 0) break;
                tried[c] = 1;
                pl = plan_load(c);
                if (pl.kind == L_NONE) {
                    fprintf(out, "T%d: %s cannot be loaded, not enough memory, skipped\n", t,
                            P[c].pid);
                    continue;
                }
                sel = c;
                plan = pl;
                break;
            }
        }

        if (sel < 0) { /* nothing runnable: idle until the next arrival */
            int na = -1;
            for (int i = 0; i < N; i++)
                if (!P[i].done && P[i].arrival > t) {
                    na = P[i].arrival;
                    break;
                }
            if (na < 0) break; /* safety: cannot make progress */
            fprintf(out, "T%d to T%d: CPU idle, no process ready\n", t, na);
            t = na;
            continue;
        }

        /* 1. context switch */
        if (last_proc >= 0 && last_proc != sel && CSW > 0) {
            fprintf(out, "T%d to T%d: CPU idle, context switch from %s to %s\n", t, t + CSW,
                    P[last_proc].pid, P[sel].pid);
            t += CSW;
        }
        last_proc = sel;

        /* 2. swapping */
        p_kind = plan.kind;
        if (p_kind != L_RESIDENT) do_swap(sel, plan);

        if (ALG == A_RR) {
            for (int k = qpos; k < rq_n - 1; k++) rq[k] = rq[k + 1];
            rq_n--;
        }

        /* 3. memory map, 4. execution */
        print_memory_map(sel);
        {
            int t0 = t;
            int s = P[sel].start, e = P[sel].start + P[sel].mem;
            if (ALG == A_FCFS || ALG == A_SJF || ALG == A_PRIO) {
                int run = P[sel].remaining;
                t += run;
                exec_total += run;
                P[sel].remaining = 0;
            } else if (ALG == A_SRT || ALG == A_PPRIO) {
                for (;;) {
                    int preempt = 0;
                    t++;
                    exec_total++;
                    P[sel].remaining--;
                    if (P[sel].remaining == 0) break;
                    for (int i = 0; i < N; i++) {
                        if (i == sel || P[i].done || P[i].arrival > t) continue;
                        /* a process that cannot be loaded cannot preempt */
                        if (better(i, sel) && plan_load(i).kind != L_NONE) {
                            preempt = 1;
                            break;
                        }
                    }
                    if (preempt) break;
                }
            } else { /* RR */
                int run = P[sel].remaining < QUANTUM ? P[sel].remaining : QUANTUM;
                t += run;
                exec_total += run;
                P[sel].remaining -= run;
            }
            fprintf(out, "T%d to T%d: %s executing in [%d-%d]\n", t0, t, P[sel].pid, s, e);
        }

        if (P[sel].remaining == 0) {
            terminate(sel);
            done_count++;
            last_term = t;
        } else if (ALG == A_RR) {
            /* arrivals before the quantum end go first, then the preempted
               process, then arrivals exactly at the quantum end */
            admit(1);
            rq[rq_n++] = sel;
        }
    }

    if (last_term > 0)
        fprintf(out, "CPU utilization = %d/%d = %.2f%%\n", exec_total, last_term,
                100.0 * exec_total / last_term);
    else
        fprintf(out, "CPU utilization = 0/0 = 0.00%%\n");

    fclose(out);
    free(P);
    free(rq);
    free(resbuf);
    free(tried);
    return 0;
}
