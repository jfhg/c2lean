int counter = 0;
int table[4] = {10, 20, 30, 40};

//@ semantics Safe32;
//@ requires c:i < 4;
//@ ensures  result == getAt old table c:i;
int get(int i) { return table[i]; }

//@ semantics Safe32;
//@ requires old counter < 2147483647;
//@ ensures  cur counter == old counter + 1;
void bump(void) { counter++; }

//@ semantics Safe32;
//@ ensures  result == old counter;
int read_counter(void) { return counter; }
