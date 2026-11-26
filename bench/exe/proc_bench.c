// Time whole processes: for each input file, run every program REPS times with the file on
// standard input and standard output discarded, interleaved round by round, and print the
// median and best wall-clock time per program.
//
//   proc_bench REPS_SMALL REPS_LARGE FILE... -- NAME=PATH[@OUTFILE]...
//
// With @OUTFILE the program's standard output goes to that file, created for the run, instead
// of /dev/null. The file is removed after each run, outside the timed region, so no program is
// charged for freeing an earlier run's output.
//
// A file of 8 MB or more gets REPS_LARGE rounds. Output: one line per (file, program):
//   file bytes program median_us best_us exit user_us sys_us minor_faults   (the last three: means)
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static double now_us(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}
static int cmp(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return x < y ? -1 : x > y;
}
static double g_user, g_sys, g_flt;
static double run(const char *spec, const char *file, int *status) {
  char prog[512];
  const char *at = strchr(spec, '@');
  snprintf(prog, sizeof prog, "%.*s", (int)(at ? at - spec : (long)strlen(spec)), spec);
  double t0 = now_us();
  pid_t pid = fork();
  if (pid == 0) {
    int in = open(file, O_RDONLY);
    int out = at ? open(at + 1, O_WRONLY | O_CREAT | O_TRUNC, 0644) : open("/dev/null", O_WRONLY);
    if (in < 0 || out < 0) _exit(99);
    dup2(in, 0);
    dup2(out, 1);
    char *argv[] = {prog, NULL};
    execv(prog, argv);
    _exit(98);
  }
  int st = 0;
  struct rusage ru;
  wait4(pid, &st, 0, &ru);
  double t1 = now_us();
  if (at) unlink(at + 1);
  g_user = ru.ru_utime.tv_sec * 1e6 + ru.ru_utime.tv_usec;
  g_sys = ru.ru_stime.tv_sec * 1e6 + ru.ru_stime.tv_usec;
  g_flt = ru.ru_minflt;
  *status = WIFEXITED(st) ? WEXITSTATUS(st) : 200 + WTERMSIG(st);
  return t1 - t0;
}
int main(int argc, char **argv) {
  int reps_small = atoi(argv[1]), reps_large = atoi(argv[2]);
  int sep = 3;
  while (sep < argc && strcmp(argv[sep], "--")) sep++;
  int nfiles = sep - 3, nprogs = argc - sep - 1;
  for (int f = 0; f < nfiles; f++) {
    const char *file = argv[3 + f];
    struct stat st;
    if (stat(file, &st)) { perror(file); return 1; }
    int reps = st.st_size >= (8 << 20) ? reps_large : reps_small;
    double *t = malloc(sizeof(double) * reps * nprogs);
    int *code = calloc(nprogs, sizeof(int));
    double *acc = calloc(3 * nprogs, sizeof(double));
    for (int r = -1; r < reps; r++)                       // round -1 warms up
      for (int p = 0; p < nprogs; p++) {
        const char *path = strchr(argv[sep + 1 + p], '=') + 1;
        int status;
        double us = run(path, file, &status);
        if (r >= 0) {
          t[p * reps + r] = us; code[p] = status;
          acc[3 * p] += g_user; acc[3 * p + 1] += g_sys; acc[3 * p + 2] += g_flt;
        }
      }
    const char *base = strrchr(file, '/');
    for (int p = 0; p < nprogs; p++) {
      qsort(t + p * reps, reps, sizeof(double), cmp);
      char name[64];
      snprintf(name, sizeof name, "%.*s", (int)(strchr(argv[sep + 1 + p], '=') - argv[sep + 1 + p]), argv[sep + 1 + p]);
      printf("%s %lld %s %.1f %.1f %d %.1f %.1f %.0f\n", base ? base + 1 : file, (long long)st.st_size, name,
             t[p * reps + reps / 2], t[p * reps], code[p], acc[3 * p] / reps, acc[3 * p + 1] / reps,
             acc[3 * p + 2] / reps);
    }
    fflush(stdout);
    free(t);
    free(code);
    free(acc);
  }
  return 0;
}
