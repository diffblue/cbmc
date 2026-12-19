// A complex type has the alignment of its real type (C11 6.2.5p13), so that
// a struct pads before a complex member and to a multiple of that
// alignment.
struct CD
{
  char c;
  _Complex double z;
};

struct CF
{
  char c;
  _Complex float z;
  char d;
};

_Static_assert(_Alignof(_Complex double) == _Alignof(double), "double");
_Static_assert(_Alignof(_Complex float) == _Alignof(float), "float");
_Static_assert(
  __builtin_offsetof(struct CD, z) == _Alignof(double),
  "offsetof(struct CD, z)");
_Static_assert(
  sizeof(struct CD) == _Alignof(double) + 2 * sizeof(double),
  "sizeof(struct CD)");
_Static_assert(
  __builtin_offsetof(struct CF, z) == _Alignof(float),
  "offsetof(struct CF, z)");
_Static_assert(
  sizeof(struct CF) == 2 * _Alignof(float) + 2 * sizeof(float),
  "sizeof(struct CF)");

int main(void)
{
  return 0;
}
