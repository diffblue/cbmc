int main()
{
  __CPROVER_integer a, b, c;
  a = 0;
  b = a;
  b++;
  b *= 100;
  __CPROVER_assume(c < -5 && c > -7);
  __CPROVER_assert(0, "show the values");
  return 0;
}
