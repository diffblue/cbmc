union U
{
  int i;
  unsigned u;
};

int main()
{
  union U x;
  x.i = -1;
  unsigned r1 = x.u;
  __CPROVER_assert(r1 == 0xffffffffu, "read a union member of other sign");

  int i = -1;
  unsigned r2 = *(unsigned *)&i;
  __CPROVER_assert(r2 == 0xffffffffu, "read an int as unsigned");

  return 0;
}
