// `enum U` is not declared, so the bit-field has an incomplete type, which
// GCC and Clang reject.

struct S
{
  enum U : 2;
  char c;
};

int main(void)
{
  return 0;
}
