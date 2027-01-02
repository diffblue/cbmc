typedef long long int64;

// C23 6.7.2.2: an enumerated type with a fixed underlying type is complete
// once its enum type specifier ends, before (or without) its enumerators.
// systemd's forward.h does this, and sd-json.h repeats the typedef with the
// definition.
enum flags : int64;
typedef enum flags flags_t;

_Static_assert(sizeof(enum flags) == sizeof(long long), "complete");
_Static_assert(_Alignof(flags_t) == _Alignof(long long), "alignment");

struct holder
{
  flags_t f;
  char c;
};

_Static_assert(sizeof(struct holder) == 2 * sizeof(long long), "member");

// a compatible redeclaration, with or without the underlying type
enum flags : long long;
enum flags;

// C11 6.7p3 permits repeating a typedef of the same type
typedef enum flags : int64
{
  F_A = 1,
  F_B = (int64)1 << 40
} flags_t;

enum flags : int64;

// The type is complete in its own enumerator list.
enum self : unsigned char
{
  S_SIZE = sizeof(enum self)
};

_Static_assert(S_SIZE == 1, "complete in enumerator list");

int main(void)
{
  flags_t f = F_B;
  struct holder h = {F_A, 0};
  return f != F_B || h.f != F_A;
}
