#include <assert.h>

#ifdef __GNUC__
typedef int v4si __attribute__((vector_size(16)));
typedef unsigned char v8qu __attribute__((vector_size(8)));
typedef signed char v8qi __attribute__((vector_size(8)));
#endif

int main()
{
#ifdef __GNUC__
  // GCC (and Clang) convert a scalar operand of a vector comparison to a
  // vector with the scalar in each element.
  v4si a = {0, 1, 2, 3};
  v4si ne = a != 0;
  assert(ne[0] == 0 && ne[1] == -1 && ne[2] == -1 && ne[3] == -1);
  v4si lt = 1 < a;
  assert(lt[0] == 0 && lt[1] == 0 && lt[2] == -1 && lt[3] == -1);
  v4si eq = a == 2;
  assert(eq[0] == 0 && eq[1] == 0 && eq[2] == -1 && eq[3] == 0);

  // The result has signed elements of the width of the operand elements.
  v8qu b = {0, 1, 255, 3, 4, 5, 6, 7};
  v8qi ge = b >= 3;
  assert(ge[0] == 0 && ge[2] == -1 && ge[3] == -1);
#endif
  return 0;
}
