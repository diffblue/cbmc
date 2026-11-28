constexpr unsigned long round_up(unsigned long x)
{
  unsigned long c = 1;
  while(c < x)
    c <<= 1;
  return c;
}

constexpr long all(long x)
{
  x += 10; // 17
  x -= 2;  // 15
  x *= 4;  // 60
  x /= 7;  // 8
  x %= 5;  // 3
  x <<= 4; // 48
  x >>= 1; // 24
  x |= 3;  // 27
  x &= 25; // 25
  x ^= 6;  // 31
  return x;
}

constexpr long shift_right(long x)
{
  x >>= 1;
  return x;
}

constexpr unsigned long unsigned_shift_right(unsigned long x)
{
  x >>= 2;
  return x;
}

template <unsigned Small>
struct small_set
{
  static constexpr unsigned long round(unsigned long x)
  {
    unsigned long c = 1;
    while(c < x)
      c <<= 1;
    return c;
  }
  static constexpr unsigned long N = round(Small);
  const void *storage[N];
};

int main()
{
  static_assert(round_up(3) == 4, "<<= in a loop");
  static_assert(all(7) == 31, "every compound assignment");
  static_assert(shift_right(-8) == -4, "arithmetic shift");
  static_assert(unsigned_shift_right(48) == 12, "logical shift");
  small_set<3> s;
  __CPROVER_assert(sizeof(s.storage) == 4 * sizeof(void *), "array bound");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
