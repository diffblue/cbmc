#include <assert.h>

struct s
{
  int x, y;
};

// Objects with static storage duration are initialized in an order unrelated to
// their declarations, here the names of the const objects sort last.
static const unsigned z_max_s16 = 0x7fff;
static const unsigned a_round_up = (z_max_s16 + 2) / 3 * 3;
static const int z_arr[] = {1, 2, 3};
static int a_elem = z_arr[2];
static const struct s z_s = {1, 2};
static int a_member = z_s.y;
static struct s a_copy = z_s;
static const double z_d = 1.5;
static double a_d = z_d * 2;
static int z_x;
static int *const z_ptr = &z_x;
static int *a_ptr = z_ptr + 1;
static const int z_index = 1;
// the address of a const object is not replaced by its value
static const int *a_addr = &z_arr[z_index];

int f(void)
{
  // the original reproducer (libgcrypt's sntrup761.c)
  static const unsigned max_s16 = 0x7fff;
  static const unsigned round_up = (max_s16 + 2) / 3 * 3;
  // libgcrypt's Fq_freeze: max_fq's initializer is constant after folding
  static const unsigned max_fq = 2 * ((4591 - 1) / 2) * ((4591 - 1) / 2);
  static const unsigned max_fq_round_up = (max_fq + (4591 - 1)) / 4591 * 4591;
  const int automatic = 42;
  static int from_automatic = automatic;
  static int from_file_scope = z_arr[0] + z_s.x;
  assert(round_up == 32769);
  assert(max_fq_round_up == 10536345);
  assert(from_automatic == 42);
  assert(from_file_scope == 2);
  return from_automatic;
}

int main(void)
{
  assert(a_round_up == 32769);
  assert(a_elem == 3);
  assert(a_member == 2);
  assert(a_copy.x == 1 && a_copy.y == 2);
  assert(a_d == 3.0);
  assert(a_ptr == &z_x + 1);
  assert(a_addr == &z_arr[1]);
  f();
  return 0;
}
