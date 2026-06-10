// Reading a member of a compound literal must keep the checks of the
// literal's other initializers.
struct S
{
  int a, b;
};

int main(void)
{
  int z = 0;
  int a1[(struct S){1 / z, 3}.b];
  int a2[(struct S){1 / 0, 3}.b];
  int *p = 0;
  int a3[(struct S){*p, 3}.b];
  a1[0] = a2[0] = a3[0] = 0;
  return 0;
}
