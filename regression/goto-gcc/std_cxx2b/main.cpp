constexpr int f() noexcept(true)
{
  if consteval
  {
    return 1;
  }
  else
  {
    return 2;
  }
}
static_assert(f() == 1, "constant evaluation");
using nullptr_type = decltype(nullptr);
int main()
{
  nullptr_type p = nullptr;
  return p == nullptr && f() == 2 ? 0 : 1;
}
