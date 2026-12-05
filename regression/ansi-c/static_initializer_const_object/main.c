// The initializer of an object with static storage duration must be a
// constant expression. As permitted by C11 6.6p10, GCC and Clang also accept
// the values of const-qualified, non-volatile objects with constant
// initializers there (libgcrypt's cipher/sntrup761.c relies on this).

struct s
{
  int x, y;
};

static const int file_arr[] = {1, 2, 3};
static const struct s file_s = {1, 2};
static int file_x;
static int *const file_ptr = &file_x;

int f(int v)
{
  static const unsigned max_s16 = 0x7fff;
  static const unsigned round_up = (max_s16 + (3 - 1)) / 3 * 3;
  // libgcrypt's Fq_freeze: max_fq's initializer is constant after folding
  static const unsigned max_fq = 2 * ((4591 - 1) / 2) * ((4591 - 1) / 2);
  static const unsigned max_fq_round_up = (max_fq + (4591 - 1)) / 4591 * 4591;
  static const unsigned shift = 17;
  static const unsigned mul = (1U << shift) / 3 + 1;
  static const double d = 1.5;
  static double twice = d * 2;
  const int automatic = 42;
  static int from_automatic = automatic;
  static int elem = file_arr[2];
  static int member = file_s.y;
  static struct s copy = file_s;
  static int *ptr = file_ptr + 1;
  static int cond = automatic ? 1 : 2;
  // the address of a const object is kept, the index is replaced
  static const int *addr = &file_arr[shift - 16];
  return v % round_up + v % max_fq_round_up + mul + (int)twice +
         from_automatic + elem + member + copy.x + (ptr != 0) + cond + *addr;
}

int main(void)
{
  return f(1) == 0;
}
