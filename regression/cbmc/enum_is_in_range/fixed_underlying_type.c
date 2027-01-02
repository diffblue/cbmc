#include <assert.h>

// C23 6.7.2.2: an enumerated type with a fixed underlying type can hold every
// value of that type, not only the enumerators.
enum level : unsigned char
{
  LOW = 0,
  HIGH = 1
};

enum : signed char
{
  ANON_A = -1,
  ANON_B = 1
} anon;

enum no_fixed_type
{
  NFT_A,
  NFT_B
};

int main(void)
{
  unsigned char raw = 200;
  enum level l = (enum level)raw;
  assert(l == 200);

  anon = (signed char)-100;
  assert(anon == -100);

  // __CPROVER_enum_is_in_range still tests for one of the enumerators
  assert(!__CPROVER_enum_is_in_range(l));

  enum no_fixed_type n = (enum no_fixed_type)raw;
  return n;
}
