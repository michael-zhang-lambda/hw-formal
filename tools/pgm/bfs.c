#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "model.h"
/* Explicit-state BFS over single-transition steps. Prints reachable count, whether bad is
   reachable (with a shortest input trace), and per-variable value statistics. */
static int INV = -1;           /* index of dve_invalid */
static int BYTES;              /* packed size */
static uint8_t *store; static uint32_t *parent; static uint8_t *pfire;
static size_t nstates = 0, cap;
static uint32_t *table; static size_t tcap;
static void pack(const uint32_t *s, uint8_t *b) { int o = 0; for (int k = 0; k < NS; k++) { b[o++] = s[k] & 255; if (widths[k] > 8) b[o++] = s[k] >> 8; } }
static void unpack(const uint8_t *b, uint32_t *s) { int o = 0; for (int k = 0; k < NS; k++) { s[k] = b[o++]; if (widths[k] > 8) s[k] |= (uint32_t)b[o++] << 8; } }
static uint64_t h(const uint8_t *b) { uint64_t x = 1469598103934665603ull; for (int i = 0; i < BYTES; i++) { x ^= b[i]; x *= 1099511628211ull; } return x; }
static long insert(const uint8_t *b, uint32_t par, uint8_t f) {
  size_t i = h(b) & (tcap - 1);
  while (table[i]) { if (!memcmp(store + (size_t)(table[i] - 1) * BYTES, b, BYTES)) return -1; i = (i + 1) & (tcap - 1); }
  if (nstates == cap) { fprintf(stderr, "out of capacity\n"); exit(2); }
  memcpy(store + nstates * BYTES, b, BYTES); parent[nstates] = par; pfire[nstates] = f;
  table[i] = ++nstates; return nstates - 1;
}
int main(int argc, char **argv) {
  cap = argc > 1 ? strtoull(argv[1], 0, 10) : 20000000; tcap = 1; while (tcap < cap * 2) tcap <<= 1;
  BYTES = 0; for (int k = 0; k < NS; k++) { BYTES += widths[k] > 8 ? 2 : 1; if (!strcmp(names[k], "dve_invalid")) INV = k; }
  store = malloc(cap * BYTES); parent = malloc(cap * 4); pfire = malloc(cap); table = calloc(tcap, 4);
  uint32_t s[NS], n[NS], mn[NS], mx[NS]; uint8_t in[NI], b[512]; static uint8_t seen[NS][256];
  memset(in, 0, NI); memset(s, 0, sizeof s); init(s, in);
  for (int k = 0; k < NS; k++) { mn[k] = 0xffffffff; mx[k] = 0; }
  pack(s, b); insert(b, 0xffffffff, 255);
  size_t head = 0; long badidx = -1; int badfire = -1;
  while (head < nstates) {
    unpack(store + head * BYTES, s);
    for (int k = 0; k < NS; k++) { if (s[k] < mn[k]) mn[k] = s[k]; if (s[k] > mx[k]) mx[k] = s[k]; seen[k][s[k] & 255] = 1; }
    for (int f = 0; f < NI; f++) {
      memset(in, 0, NI); in[f] = 1;
      if (badidx < 0 && bad(s, in)) { badidx = head; badfire = f; }
      step(s, in, n);
      if (n[INV]) continue;
      pack(n, b); insert(b, head, f);
    }
    head++;
    if ((head & 0xfffff) == 0) fprintf(stderr, "explored %zu, stored %zu\n", head, nstates);
  }
  printf("reachable %zu\n", nstates);
  if (badidx >= 0) {
    printf("BAD reachable at state %ld (fire %d)\ntrace (fires, oldest first):", badidx, badfire);
    long tr[100000]; int L = 0; for (long x = badidx; x != 0; x = parent[x]) tr[L++] = x;
    for (int j = L - 1; j >= 0; j--) printf(" %d", pfire[tr[j]]); printf(" | %d\n", badfire);
  } else printf("BAD unreachable\n");
  FILE *fo = fopen("stats.txt", "w");
  for (int k = 0; k < NS; k++) { fprintf(fo, "%d %s w=%d min=%u max=%u vals=", k, names[k], widths[k], mn[k], mx[k]); for (int v = 0; v < 256; v++) if (seen[k][v]) fprintf(fo, "%d,", v); fprintf(fo, "\n"); }
  fclose(fo);
  FILE *fs = fopen("states.bin", "wb"); fwrite(&BYTES, 4, 1, fs); fwrite(store, BYTES, nstates, fs); fclose(fs);
  return 0;
}
