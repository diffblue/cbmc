struct optional_like
{
  bool engaged;
  explicit operator bool() const
  {
    return engaged;
  }
};

struct empty
{
};

int main()
{
  optional_like o{true};
  // the expansion of Catch2's REQUIRE(o) with GCC
  (void)__builtin_constant_p(o);
  __CPROVER_assert(__builtin_constant_p(o) == 0, "class object");
  __CPROVER_assert(__builtin_constant_p(empty{}) == 0, "class prvalue");
  __CPROVER_assert(__builtin_constant_p(1) == 1, "integer constant");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
