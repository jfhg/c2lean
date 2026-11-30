// UB: one-past-the-end write (a[n] = 1 after filling a[0..n)).
// Needs the Phase 2 allocation table to be detected.
int offbyone(int *a, int n) {
  int i;
  for (i = 0; i < n; i++) a[i] = i;
  a[n] = 1;                 // one past the end
  return a[0];
}
