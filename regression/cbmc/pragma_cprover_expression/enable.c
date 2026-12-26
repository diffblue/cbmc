int nondet_int();

void main()
{
  int a = nondet_int();
  int b = nondet_int();
  int c = a +
#pragma CPROVER check enable "signed-overflow"
          (a + b);
#pragma CPROVER check pop
}
