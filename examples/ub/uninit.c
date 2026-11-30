// UB: read of an uninitialised local.  Needs the Phase 2 per-cell
// initialised bit; today an unwritten cell reads 0.
int uninit(int c) {
  int x;
  if (c > 0) { x = 1; }
  return x + 1;
}
