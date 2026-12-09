struct S
{
  short b[2][1][2];
};

int main(void)
{
  struct S s, arr[2];
  unsigned i;
  __CPROVER_assume(i < 2);
  s.b[1][0][1] = 7;

  // Storing s at a non-constant index makes the decision procedure build a
  // struct from the fields of s; reading arr[i].b[1] then rebuilds an array
  // of arrays from the bits of arr[i].
  arr[i] = s;

  __CPROVER_assert(arr[i].b[1][0][1] == 7, "stored element");
  __CPROVER_assert(0, "WRONG (must FAIL)");

  return 0;
}
