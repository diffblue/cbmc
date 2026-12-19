int a[10];

int main()
{
  int i, j;

  // The SMT2 function for the address of an array element is named after
  // the pointer type and the index type, because its signature includes the
  // sort of the index. The C front end gives every subscript the same index
  // type, so this test only checks the name; unit/solvers/smt2/smt2_conv.cpp
  // covers index types that differ.
  int x = a[i];
  int y = a[j];

  __CPROVER_assert(x == y, "x equals y");

  return 0;
}
