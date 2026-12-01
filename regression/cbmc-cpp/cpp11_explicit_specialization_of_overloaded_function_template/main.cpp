struct sortt
{
  int id;
  template <typename T>
  const T *cast() const &;
  template <typename T>
  T cast() &&;
};

struct bool_sortt : sortt
{
};

// N5008 [temp.deduct.decl]/1: the explicit specializations of two member
// templates whose function types differ in their qualifiers only
template <>
const bool_sortt *sortt::cast<bool_sortt>() const &
{
  return id == 1 ? static_cast<const bool_sortt *>(this) : nullptr;
}

template <>
bool_sortt sortt::cast<bool_sortt>() &&
{
  bool_sortt b;
  b.id = id + 10;
  return b;
}

namespace convert
{
template <typename T>
T from(int);
template <typename T>
T from(const char *);

// ... and of two function templates whose function types differ in their
// parameter types
template <>
long from<long>(int i)
{
  return i + 1;
}

template <>
long from<long>(const char *s)
{
  return s[0];
}
} // namespace convert

int main()
{
  sortt s{1};
  __CPROVER_assert(s.cast<bool_sortt>() == &s, "lvalue overload");
  __CPROVER_assert(sortt{2}.cast<bool_sortt>().id == 12, "rvalue overload");
  __CPROVER_assert(convert::from<long>(2) == 3, "int overload");
  __CPROVER_assert(convert::from<long>("a") == 'a', "pointer overload");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
