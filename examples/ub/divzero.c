// UB: division by zero.  Today the frontend does not translate `sdiv`
// at all (fails closed) — Phase 1 adds it and makes the machine err.
int divzero(int a, int b) { return a / b; }
