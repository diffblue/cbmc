// C11 6.7.6.2p2: an object with static storage duration must not have a
// variable length array type, and an identifier with a variably modified type
// must have block scope or function prototype scope. A block-scope object with
// static storage duration may thus have a pointer to a variable length array
// type, as in example 4 of C11 6.7.6.2p10. Autoconf's AC_C_VARARRAYS uses
// that example to check for VLA support.

extern int n;
int B[100];

// Array sizes in type names are not evaluated in a constant expression.
int *p = (int *)(int (*)[n])B;
unsigned long size_of_pointer = sizeof(int (*)[n]);

int fvla(int m, int C[m][m])
{
  typedef int VLA[m][m];
  VLA x;
  int D[m];
  int(*s)[m];
  static int(*q)[m] = &B;
  static int(*r)[m] = (int(*)[m])B;
  static int(**pp)[m];
  static int(*ap[2])[m];
  static unsigned long z;
  // this type name does not belong to the declaration of z
  z = sizeof(int[m]);
  return C && &x[0][0] == &D[0] && s == q && r && pp && ap[0] && z;
}

int main(void)
{
  return 0;
}
