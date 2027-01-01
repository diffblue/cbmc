// Unnamed bit-fields of enum type with GNU attributes before the type,
// before the tag, after the tag and after the width.

enum E
{
  A,
  B
};

struct attributes
{
  __attribute__((packed)) enum E : 1;
  enum __attribute__((packed)) E : 2;
  enum E __attribute__((packed)) : 2;
  enum E : 2 __attribute__((aligned(4)));
  const __attribute__((packed)) enum E : 1;
  char c;
};

int main(void)
{
  return 0;
}
