// _Generic associations for enum types. After `enum E`, a ':' followed by a
// type name starts a C23 fixed underlying type; followed by anything else, it
// separates the type name of the association from its value.

enum E
{
  A,
  B
};

enum F : unsigned char
{
  X
};

enum E e;
enum F f;
int i;

_Static_assert(_Generic(e, enum E: 1, default: 0) == 1, "enum E");
_Static_assert(_Generic(f, enum E: 1, enum F: 2, default: 0) == 2, "enum F");
_Static_assert(_Generic(i, enum E: 1, default: 0) == 0, "int");
_Static_assert(_Generic(i, const enum E: 1, default: 0) == 0, "const enum E");
_Static_assert(
  _Generic(e, volatile enum E: 1, enum E: (2), default: 0) == 2,
  "volatile enum E");

int main(void)
{
  int x = 0;
  // the value of an association is an assignment expression
  int r = _Generic(e, enum E: x = 1, default: 0);
  return r == 1 && x == 1 ? 0 : 1;
}
