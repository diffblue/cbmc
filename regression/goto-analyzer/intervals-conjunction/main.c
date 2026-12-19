int nondet_int();

int main()
{
  int x = nondet_int();
  int y = nondet_int();
  __CPROVER_assume(x > 0 && x < 10);
  __CPROVER_assume(y > 0 && y < 10);

  __CPROVER_assert(x >= 1 && x <= 9, "holds");
  __CPROVER_assert(x + y <= 3 && x > 0, "fails for x = y = 9");
  __CPROVER_assert(x != y && x > 0, "fails for x = y");

  return 0;
}
