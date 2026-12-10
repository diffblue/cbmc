int nondet_int();

int main()
{
  int x = nondet_int();
  int y = nondet_int();
  __CPROVER_assume(y > 0 && y < 10);
  int r = x / y;

  int z = 7;
  int w = 3;
  int r2 = z / w;

  return 0;
}
