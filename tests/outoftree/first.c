// Out-of-tree smoke test: a user's own C file, translated, built and
// proved against the c2lean LIBRARY only (no examples involved).
//@ semantics Safe32;
//@ requires valid c:a 8;
//@ ensures  result == old (c:a + 4);
int second(int *a) { return a[1]; }
