//@ optimize O1;
//@ using Specs.Sum;
//@ semantics Safe32;
//@ requires valid c:a (4 * c:n);
//@ requires c:n <= 8 && c:a + 4 * c:n <= 1024 && SmallSum old c:a c:n;
//@ ensures  result == SumAt old c:a c:n;
int sum(int *a, int n) {
  int s = 0, i = 0;
  while (i < n) { s += a[i]; i++; }
  return s;
}
