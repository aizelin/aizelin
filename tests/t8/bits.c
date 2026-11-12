/* T8 : operations sur les bits (feuilles, entiers seulement). */
unsigned popcount(unsigned x) {
  unsigned n = 0;
  while (x != 0) { n += x & 1u; x >>= 1; }
  return n;
}
unsigned mix(unsigned x) {
  x ^= x << 13; x ^= x >> 17; x ^= x << 5;
  return x;
}
int sar(int x, int k) { return (x >> 3) | (k << 2); }
