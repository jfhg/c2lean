//@ optimize O1;
/*
 * XTEA (eXtended Tiny Encryption Algorithm), Needham & Wheeler 1997.
 * 32-round Feistel block cipher, 64-bit block / 128-bit key, operating on
 * uint32 words (no byte memory needed).  The verified property:
 *
 *     decrypt undoes encrypt, for EVERY key and EVERY plaintext.
 *
 * Note on `sum`: the classic reference pairs encrypt's post-incremented
 * sum with a decrypt starting at 32*delta and decrementing BEFORE use;
 * here decrypt starts at 31*delta and decrements AFTER use, which is the
 * same schedule round-for-round (verified by cross-check, `make
 * calibrate`) and keeps both loops in use-then-update shape.
 */

typedef unsigned int uint32;

#define DELTA 0x9E3779B9u

void encrypt(uint32 v[2], const uint32 k[4]) {
    uint32 v0 = v[0], v1 = v[1], sum = 0;
    for (uint32 i = 0; i < 32; i++) {
        v0 += ((v1 << 4) + k[0]) ^ (v1 + sum) ^ ((v1 >> 5) + k[1]);
        v1 += ((v0 << 4) + k[2]) ^ (v0 + sum) ^ ((v0 >> 5) + k[3]);
        sum += DELTA;
    }
    v[0] = v0;
    v[1] = v1;
}

void decrypt(uint32 v[2], const uint32 k[4]) {
    uint32 v0 = v[0], v1 = v[1], sum = 0x28B7BD67u; /* 31 * DELTA mod 2^32 */
    for (uint32 i = 0; i < 32; i++) {
        v1 -= ((v0 << 4) + k[2]) ^ (v0 + sum) ^ ((v0 >> 5) + k[3]);
        v0 -= ((v1 << 4) + k[0]) ^ (v1 + sum) ^ ((v1 >> 5) + k[1]);
        sum -= DELTA;
    }
    v[0] = v0;
    v[1] = v1;
}

//@ semantics Safe32;
//@ requires valid c:v 8 && valid c:k 16;
//@ requires c:v + 8 <= 1024 && c:k + 16 <= 1024 && (c:v + 8 <= c:k || c:k + 16 <= c:v) && old c:v < 4294967296 && old (c:v + 4) < 4294967296;
//@ ensures  getAt cur c:v 0 == getAt old c:v 0 && getAt cur c:v 1 == getAt old c:v 1;
void xtea(uint32 v[2], const uint32 k[4]) {
    encrypt(v, k);
    decrypt(v, k);
}
