#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "model.h"
/* Read states.bin; output, for every pair of non-constant variables, the set of observed value pairs
   (values must be < 16). Format per line: i j v1,w1 v2,w2 ...  plus unary sets "i -1 v ..." */
int main(void) {
  FILE *f = fopen("states.bin", "rb"); int B; fread(&B, 4, 1, f);
  fseek(f, 0, SEEK_END); long sz = ftell(f) - 4; fseek(f, 4, SEEK_SET);
  size_t n = sz / B; uint8_t *st = malloc(sz); fread(st, B, n, f); fclose(f);
  int off[NS], o = 0; for (int k = 0; k < NS; k++) { off[k] = o; o += widths[k] > 8 ? 2 : 1; }
  uint16_t seen1[NS]; memset(seen1, 0, sizeof seen1);
  for (size_t s = 0; s < n; s++) for (int k = 0; k < NS; k++) { int v = st[s*B+off[k]]; if (widths[k] > 8 && st[s*B+off[k]+1]) { fprintf(stderr,"wide\n"); return 1; } if (v >= 16) { fprintf(stderr, "big %d\n", v); return 1; } seen1[k] |= 1 << v; }
  int nc[NS], m = 0; for (int k = 0; k < NS; k++) if (__builtin_popcount(seen1[k]) > 1) nc[m++] = k;
  fprintf(stderr, "%zu states, %d nonconst\n", n, m);
  /* column-major copy of non-constant vars for speed */
  uint8_t *col = malloc((size_t)m * n);
  for (int a = 0; a < m; a++) for (size_t s = 0; s < n; s++) col[(size_t)a*n+s] = st[s*B+off[nc[a]]];
  free(st);
  for (int k = 0; k < NS; k++) { printf("%d -1", k); for (int v = 0; v < 16; v++) if (seen1[k] >> v & 1) printf(" %d", v); printf("\n"); }
  for (int a = 0; a < m; a++) {
    uint8_t *ca = col + (size_t)a*n;
    for (int b = a+1; b < m; b++) {
      uint8_t *cb = col + (size_t)b*n; uint8_t tab[256] = {0};
      for (size_t s = 0; s < n; s++) tab[ca[s]*16+cb[s]] = 1;
      printf("%d %d", nc[a], nc[b]); for (int x = 0; x < 256; x++) if (tab[x]) printf(" %d,%d", x/16, x%16); printf("\n");
    }
  }
  return 0;
}
