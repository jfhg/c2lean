//@ optimize O1;
//@ using Specs.Ptr;

// The pointer-arithmetic rung under the SAFETY lens: address addition,
// pointer comparison and dereference are exactly the operations that go
// out of bounds in real C.  Each spec declares the array window `(a, 4n)`
// as the only caller memory the program may touch (`valid`: allocated
// and initialised) and asserts under the Safe32 monitor that the run
// terminates without a memory fault — plus a write-footprint frame:
// `reverse` writes only inside the window, `bsearch` writes nothing at
// all.  `bsearch` additionally proves `Ptr.RetInArray`: its result is
// null or an element of the declared window.  Functional behaviour
// (reversal, search correctness) is deliberately NOT claimed here.

// Reverse a[0..n) in place with two pointers converging from the ends.
//@ semantics Safe32;
//@ requires valid c:a (4 * c:n);
//@ ensures  Prop Ptr.FrameOutside cur old c:a c:n;
void reverse(int *a, int n) {
  if (n <= 0) return;
  int *lo = a;
  int *hi = &a[n - 1];
  while (lo < hi) {
    int t = *lo;
    *lo = *hi;
    *hi = t;
    lo = lo + 1;
    hi = hi - 1;
  }
}

// Binary search for `key` in the sorted range a[0..n).  Reads only.
// The window is tracked as a base pointer plus a length, so every
// address comes from `gep` (pointer scaling inside the machine's gep).
//@ semantics Safe32;
//@ requires valid c:a (4 * c:n);
//@ ensures  Prop Ptr.SameAll cur old;
//@ ensures  Prop Ptr.RetInArray c:a c:n result;
int *bsearch(int key, int *a, int n) {
  int *lo = a;
  int len = n;
  while (len > 0) {
    int half = len / 2;
    int *mid = lo + half;
    if (*mid < key) { lo = mid + 1; len = len - (half + 1); }
    else len = half;
  }
  if (lo < a + n && *lo == key) return lo;
  return 0;
}
