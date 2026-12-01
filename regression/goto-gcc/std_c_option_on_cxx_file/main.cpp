constexpr int f() noexcept(true)
{
  return 1;
}
static_assert(f() == 1, "constexpr");
using nullptr_type = decltype(nullptr);
int main()
{
  nullptr_type p = nullptr;
  return p == nullptr ? 0 : 1;
}
