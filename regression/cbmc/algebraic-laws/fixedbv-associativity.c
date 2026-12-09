typedef __CPROVER_fixedbv[8][4] fixed;

int main(void)
{
  fixed a, b, c;
  __CPROVER_assert((a * b) * c == a * (b * c), "associativity");
  return 0;
}
