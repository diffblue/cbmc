// The unnamed bit-field has type `enum F`, which has 8 bits, so a width of 9
// is an error, which GCC and Clang report as well.

enum F : unsigned char
{
  F0
};

struct S
{
  enum F : 9;
  char c;
};

int main(void)
{
  return 0;
}
