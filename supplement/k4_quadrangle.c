/* Enumerate 4x4 Latin arrays (entries distinct in every row and column), symbols labelled in
 * order of first appearance (row-major), with no intercalate; report those without a transversal. */
#include <stdio.h>
#include <stdint.h>
static int L[4][4]; static long long leaves = 0, notrans = 0, quadok = 0;
static int perms[24][4]; static int np = 0;
static void genp(int *p, int i, int used) { if (i == 4) { for (int t = 0; t < 4; t++) perms[np][t] = p[t]; np++; return; }
  for (int v = 0; v < 4; v++) if (!(used >> v & 1)) { p[i] = v; genp(p, i + 1, used | 1 << v); } }
static void rec(int c, int maxs) {
  if (c == 16) {
    leaves++;
    for (int q = 0; q < np; q++) { int seen = 0, ok = 1; uint32_t m = 0;
      for (int i = 0; i < 4; i++) { int s = L[i][perms[q][i]]; if (m >> s & 1) { ok = 0; break; } m |= 1u << s; }
      (void)seen; if (ok) return; }
    /* quadrangle criterion: L[i][j]=L[i2][j2] and L[i][l]=L[i2][l2] and L[k][j]=L[k2][j2]  =>  L[k][l]=L[k2][l2] */
    int quad = 1;
    for (int i1 = 0; i1 < 4 && quad; i1++) for (int i2 = 0; i2 < 4 && quad; i2++) if (i1 != i2)
    for (int j1 = 0; j1 < 4 && quad; j1++) for (int j2 = 0; j2 < 4 && quad; j2++) if (L[i1][j1] == L[i2][j2])
    for (int l1 = 0; l1 < 4 && quad; l1++) for (int l2 = 0; l2 < 4 && quad; l2++) if (L[i1][l1] == L[i2][l2])
    for (int k1 = 0; k1 < 4 && quad; k1++) for (int k2 = 0; k2 < 4 && quad; k2++)
      if (L[k1][j1] == L[k2][j2] && L[k1][l1] != L[k2][l2]) quad = 0;
    notrans++;
    if (quad) quadok++;
    if (quad && quadok <= 5) { for (int i = 0; i < 4; i++) printf("%d %d %d %d | ", L[i][0], L[i][1], L[i][2], L[i][3]); printf("\n"); }
    return;
  }
  int i = c / 4, j = c % 4;
  for (int s = 0; s <= maxs + 1 && s < 16; s++) {
    int bad = 0;
    for (int t = 0; t < j; t++) if (L[i][t] == s) bad = 1;
    for (int t = 0; t < i; t++) if (L[t][j] == s) bad = 1;
    if (bad) continue;
    /* intercalate completed by (i,j): rows i'<i, columns j'<j */
    for (int i2 = 0; i2 < i && !bad; i2++) for (int j2 = 0; j2 < j; j2++)
      if (L[i2][j2] == s && L[i2][j] == L[i][j2]) { bad = 1; break; }
    if (bad) continue;
    L[i][j] = s;
    rec(c + 1, s > maxs ? s : maxs);
  }
}
int main(void) { int p[4]; genp(p, 0, 0);
  for (int j = 0; j < 4; j++) L[0][j] = j;   /* first row canonical */
  rec(4, 3);
  printf("intercalate-free 4x4 Latin arrays (first row 0123, symbols by first appearance): %lld; without transversal: %lld; of these satisfying the quadrangle criterion: %lld\n", leaves, notrans, quadok);
  return 0; }
