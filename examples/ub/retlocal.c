// UB: returning the address of a local.  Caught for free by the Phase 2
// frame pop (the address is dead after the return).
int *retlocal(int x) {
  int v = x;
  return &v;
}
