typedef __CPROVER_fixedbv[8][4] fixed;

int main(void)
{
  fixed a, b, c;
  __CPROVER_assert(a * b == b * a, "commutativity");
  __CPROVER_assert((a * b) * c == c * (b * a), "commutativity, nested");
  return 0;
}
