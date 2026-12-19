// Reading a member of a compound literal must keep the reads of volatile
// variables in the literal's other initializers.
struct S
{
  int a, b;
};

int main(void)
{
  volatile int n = 2;
  int a[(struct S){n, 3}.b];
  a[0] = 0;
  return 0;
}
