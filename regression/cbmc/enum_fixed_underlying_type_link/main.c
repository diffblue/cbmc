#include <assert.h>

// module.c only has a forward declaration of the same enumerated type.
enum flags : long long;
typedef enum flags flags_t;
typedef enum flags : long long
{
  F_A = 1,
  F_B = 0x100000000LL
} flags_t;

extern flags_t current;
struct holder
{
  flags_t f;
};
void set_current(flags_t);
flags_t get(const struct holder *);

int main(void)
{
  struct holder h = {F_B};
  set_current(F_A);
  assert(current == F_A);
  assert(get(&h) == F_B);
  return 0;
}
