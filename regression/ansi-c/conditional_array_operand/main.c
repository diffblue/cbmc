// An array operand of the conditional operator is converted to a pointer to
// its first element (C11 6.3.2.1p3) before the operand types are compared, so
// a null pointer constant as the other operand gets that pointer type
// (C11 6.5.15p6), as it does when the operand is a pointer variable.
#define HAS_TYPE(e, T) __builtin_types_compatible_p(__typeof__(e), T)

char tab[256];
char reason[2053];
const char ctab[4] = "abc";
volatile char vtab[4];
int matrix[3][4];
void *vp;

int use(const char *p)
{
  return p == 0;
}

int main(int argc, char *argv[])
{
  (void)argv;
  int c = argc > 5;

  // bash, bashline.c: sh_backslash_quote(..., cond ? 0 : filename_bstab, 0)
  _Static_assert(HAS_TYPE(c ? 0 : tab, char *), "");
  // GraphicsMagick's ThrowReaderException: cond ? reason : 0
  _Static_assert(HAS_TYPE(c ? reason : 0, char *), "");
  _Static_assert(HAS_TYPE(c ? 0L : tab, char *), "");
  _Static_assert(HAS_TYPE(c ? 1 - 1 : tab, char *), "");
  _Static_assert(HAS_TYPE(c ? (void *)0 : tab, char *), "");
  _Static_assert(HAS_TYPE(c ? tab : (void *)0, char *), "");
  _Static_assert(HAS_TYPE(c ? (void *)(1 - 1) : tab, char *), "");

  // the element type keeps its qualifiers
  _Static_assert(HAS_TYPE(c ? 0 : ctab, const char *), "");
  _Static_assert(HAS_TYPE(c ? (void *)0 : ctab, const char *), "");
  _Static_assert(HAS_TYPE(c ? vtab : 0, volatile char *), "");

  // arrays of arrays decay to pointers to arrays
  _Static_assert(HAS_TYPE(c ? 0 : matrix, int(*)[4]), "");
  _Static_assert(HAS_TYPE(c ? matrix : (void *)0, int(*)[4]), "");

  // other pointer operands
  _Static_assert(HAS_TYPE(c ? tab : reason, char *), "");
  _Static_assert(HAS_TYPE(c ? vp : tab, void *), "");
  _Static_assert(HAS_TYPE(c ? "string" : 0, char *), "");

  return use(c ? 0 : tab) + use(c ? reason : 0);
}
