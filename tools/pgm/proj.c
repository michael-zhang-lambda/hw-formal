#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "model.h"
/* Server: each stdin line = NS values (a CTI pre-state). Output a small set S of variable indices such that
   no reachable state agrees with the CTI on all of S ("k1 k2 ..."), or "REACH" if the CTI is reachable. */
int main(void) {
  FILE *f = fopen("states.bin", "rb"); int B; fread(&B, 4, 1, f);
  fseek(f, 0, SEEK_END); long sz = ftell(f) - 4; fseek(f, 4, SEEK_SET);
  size_t n = sz / B; uint8_t *st = malloc(sz); fread(st, B, n, f); fclose(f);
  int off[NS], o = 0; for (int k = 0; k < NS; k++) { off[k] = o; o += widths[k] > 8 ? 2 : 1; }
  uint8_t *col = malloc((size_t)NS * n);
  for (int k = 0; k < NS; k++) for (size_t s = 0; s < n; s++) col[(size_t)k*n+s] = st[s*B+off[k]];
  free(st);
  uint32_t *idx = malloc(n * 4), *tmp = malloc(n * 4);
  fprintf(stderr, "ready %zu\n", n);
  unsigned c[NS];
  while (1) {
    for (int k = 0; k < NS; k++) if (scanf("%u", &c[k]) != 1) return 0;
    size_t m = n; for (size_t s = 0; s < n; s++) idx[s] = s;
    int S[NS], ns = 0, in[NS] = {0};
    while (m > 0 && ns < NS) {
      int best = -1; size_t bc = (size_t)-1;
      for (int k = 0; k < NS; k++) if (!in[k]) {
        if (c[k] > 255) { best = k; bc = 0; break; }
        uint8_t *ck = col + (size_t)k*n; size_t cnt = 0;
        for (size_t t = 0; t < m; t++) cnt += ck[idx[t]] == c[k];
        if (cnt < bc) { bc = cnt; best = k; }
      }
      if (bc == m) break;
      uint8_t *ck = col + (size_t)best*n; size_t m2 = 0;
      for (size_t t = 0; t < m; t++) if (ck[idx[t]] == c[best]) tmp[m2++] = idx[t];
      memcpy(idx, tmp, m2 * 4); m = m2; S[ns++] = best; in[best] = 1;
    }
    if (m > 0) { printf("REACH\n"); fflush(stdout); continue; }
    /* minimise: try removing each element */
    for (int a = ns - 1; a >= 0; a--) {
      int ok = 1;
      for (size_t s = 0; s < n && ok; s++) {
        int all = 1;
        for (int b = 0; b < ns && all; b++) if (b != a) { int k = S[b]; all = c[k] <= 255 && col[(size_t)k*n+s] == c[k]; }
        if (all) ok = 0;
      }
      if (ok) { for (int b = a; b < ns - 1; b++) S[b] = S[b+1]; ns--; }
    }
    for (int b = 0; b < ns; b++) printf("%d ", S[b]); printf("\n"); fflush(stdout);
  }
}
