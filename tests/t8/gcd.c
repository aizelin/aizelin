/* T8 : pgcd par soustractions (feuille, entiers seulement). */
int gcd(int a, int b) {
  while (a != b) {
    if (a > b) a = a - b; else b = b - a;
  }
  return a;
}
