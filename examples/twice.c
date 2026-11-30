//@ semantics Safe32;
//@ requires c:x < 1073741824;
//@ ensures  result == 2 * c:x;
int twice(int x) { return x + x; }

//@ semantics Safe32;
//@ requires c:a < 536870912 && c:b < 536870912;
//@ ensures  result == 2 * c:a + 2 * c:b;
int addtwice(int a, int b) { return twice(a) + twice(b); }
