// Unnamed bit-fields of enum type. After `enum E`, a ':' followed by a type
// name starts a C23 fixed underlying type (see fixed_underlying_type.c);
// followed by anything else, it starts the width of a bit-field.

enum E
{
  A,
  B,
  C
};

typedef int T;

// The tag E2 is also the name of a typedef.
typedef int E2;
enum E2
{
  D
};

struct widths
{
  char a;
  enum E : 0;
  char b;
  enum E : 1;
  enum E : 2;
  char c;
};

// Widths that start with a token other than a literal.
struct expressions
{
  enum E : C;
  enum E : (T)2;
  enum E : sizeof(char);
  enum E : -(-1);
  enum E2 : 0;
  enum E2 : 1;
  char c;
};

struct anonymous
{
  enum
  {
    F,
    G
  } : 2;
  char c;
};

struct declarators
{
  enum E : 2, named : 3;
  enum E : 2, : 0, : 1;
  char c;
};

struct qualifiers
{
  const enum E : 2;
  volatile enum E : 1;
  const volatile enum E : 3;
  enum E const : 2;
  char c;
};

union U
{
  enum E : 2;
  int i;
};

int main(void)
{
  struct declarators d;
  d.named = C;

  struct local
  {
    enum E : 1;
    enum E x : 2;
  } l;
  l.x = B;

  return d.named == C && l.x == B ? 0 : 1;
}
