// N5008 [class.mem.general]/8: a member function body is a complete-class
// context, where a friend declared later in the class is visible to
// argument-dependent lookup (libstdc++'s __max_size_type::operator- and
// _Bit_iterator::operator[] use the friend operator+ defined after them)
extern "C" void __CPROVER_assert(bool, const char *);

struct M
{
  unsigned long v;
  bool msb;
  constexpr M() : v(0), msb(false)
  {
  }
  template <typename T>
  constexpr M(T i) noexcept : v(i), msb(i < 0)
  {
  }
  constexpr M(unsigned long a, bool b) : v(a), msb(b)
  {
  }
  constexpr explicit operator bool() const noexcept
  {
    return v != 0 || msb;
  }
  constexpr M operator~() const noexcept
  {
    return M{~v, !msb};
  }
  constexpr M operator-() const noexcept
  {
    return operator~() + 1;
  }
  friend constexpr M operator+(M a, const M &b) noexcept
  {
    M r = a;
    r.v = a.v + b.v;
    r.msb = a.msb ^ b.msb ^ (r.v < a.v);
    return r;
  }
};

int main()
{
  M x(5);
  M y = -x;
  __CPROVER_assert(
    y.v == (unsigned long)-5 && y.msb, "friend operator declared later");

  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
