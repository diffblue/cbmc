int main(void)
{
  unsigned a, b, c, d;
  __CPROVER_assert(a * b == b * a, "commutativity");
  __CPROVER_assert((a * b) * c == c * (b * a), "associativity");
  __CPROVER_assert(a * (b + c) == c * a + b * a, "distributivity");
  __CPROVER_assert(
    a * b * (c + d) == d * b * a + a * b * c, "distributivity, 3 factors");
  __CPROVER_assert(((a & b) & c) == (c & (b & a)), "bit-wise and");
  __CPROVER_assert(((a | b) | c) == (c | (b | a)), "bit-wise or");
  __CPROVER_assert(((a ^ b) ^ c) == (c ^ (b ^ a)), "bit-wise xor");

  signed int x, y, z;
  __CPROVER_assert(x * (y + z) == x * y + x * z, "signed distributivity");
  return 0;
}
