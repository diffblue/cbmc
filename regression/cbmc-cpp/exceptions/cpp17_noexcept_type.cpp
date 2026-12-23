// C++17 [except.spec]/2: the noexcept specifier is part of the function type.
// A pointer to a non-throwing function can point to f, and converts to a
// pointer to a potentially-throwing function ([conv.fctptr]).
void f() noexcept
{
}

int main()
{
  void (*fp)() noexcept = f;
  void (*gp)() = fp;
  __CPROVER_assert(fp == &f, "pointer to noexcept function");
  __CPROVER_assert(gp == &f, "function pointer conversion");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
