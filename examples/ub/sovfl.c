// UB: signed overflow (INT_MAX + INT_MAX).  -O1 so clang marks the add
// `nsw`; today the frontend drops the flag and the machine wraps.
//@ optimize O1;
int sovfl(int a, int b) { return a + b; }
