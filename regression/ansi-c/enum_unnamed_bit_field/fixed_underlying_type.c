// After `enum E`, a ':' followed by a type name starts a C23 fixed underlying
// type, also in a struct, where the ':' might start the width of a bit-field.

typedef unsigned short T;

enum F : unsigned char
{
  F0
};
enum G : unsigned char;
enum H : T
{
  H0
};
enum I : T;

struct S
{
  enum J : unsigned char
  {
    J0
  } j;
  enum K : unsigned char;
  enum L : T
  {
    L0
  };
  enum M : T;
  enum F : 0;
  enum F : 8;
  enum H : 16;
  char c;
};

int main(void)
{
  struct S s;
  s.j = J0;
  return s.j == J0 ? 0 : 1;
}
