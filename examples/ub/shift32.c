// UB: shift by >= 32 (LLVM: poison).  Today the machine just wraps.
//@ optimize O1;
int shift32(int a, int b) { return a << b; }
