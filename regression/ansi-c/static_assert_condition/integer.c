int x;
int y;
int arr[4];

enum E
{
  E0,
  E1
};

struct T
{
  int a;
  int b;
};

// Check the condition at file, block and member scope.
#define CHECK(name, condition)                                                 \
  _Static_assert(condition, #name " at file scope");                           \
  static void name##_function(void)                                            \
  {                                                                            \
    _Static_assert(condition, #name " at block scope");                        \
  }                                                                            \
  struct name##_struct                                                         \
  {                                                                            \
    int m;                                                                     \
    _Static_assert(condition, #name " at member scope");                       \
  };

// integer constant expressions (C11 6.6p6)
CHECK(integer, 1)
CHECK(character, 'a')
CHECK(enumeration_constant, E1)
CHECK(cast_to_enumeration, (enum E)1)
CHECK(bool_cast, (_Bool)2)
CHECK(floating_constant_cast_to_int, (int)1.5)
CHECK(floating_constant_cast_to_bool, (_Bool)0.5)
CHECK(sizeof_, sizeof(int) >= 2)
CHECK(sizeof_floating, sizeof(1.5) == sizeof(double))
CHECK(alignof_, _Alignof(double) >= 1)
CHECK(offsetof_, __builtin_offsetof(struct T, b) > 0)
CHECK(builtin_constant_p, __builtin_constant_p(1))
CHECK(not_builtin_constant_p, !__builtin_constant_p(x))
CHECK(conditional, 0 ? 0 : 1)

// integer-typed expressions that GCC evaluates although they are not integer
// constant expressions, with a warning only with -pedantic
CHECK(floating_comparison, 1.5 > 1.0)
CHECK(floating_sum_cast_to_int, (int)(1.5 + 1.0) == 2)
CHECK(floating_negation, !0.0)
CHECK(floating_conjunction, 1.5 && 1)
CHECK(address_equality, &x == &x)
CHECK(address_not_null, &x != 0)
CHECK(address_order, &arr[1] > &arr[0])
CHECK(address_cast_to_bool, (_Bool)&x)
CHECK(null_pointer_cast_to_integer, (long)(void *)0 == 0)

#if __STDC_VERSION__ > 201710L
CHECK(c23_true, true)
CHECK(c23_nullptr_equality, nullptr == nullptr)
CHECK(c23_nullptr_negation, !nullptr)
#endif

#ifdef __clang__
// Clang converts any scalar condition to bool, and so does CBMC in Clang
// mode. It also evaluates expressions that GCC rejects as not constant.
CHECK(clang_floating_constant, 1.5)
CHECK(clang_long_double_constant, 1.0L)
CHECK(clang_floating_conditional, 1 ? 1 : 1.5)
CHECK(clang_pointer, (void *)1)
CHECK(clang_string_literal, "abc")
CHECK(clang_address, &x)
CHECK(clang_string_literal_element, "abc"[0])
CHECK(clang_address_inequality, &x != &y)
CHECK(clang_address_cast_to_long, (long)&x)
#endif

int main(void)
{
  return 0;
}
