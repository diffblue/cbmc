// The result of a relational, equality or logical operator has type int
// (C11 6.5.3.3, 6.5.8, 6.5.9, 6.5.13, 6.5.14), also for typeof.
#ifdef __GNUC__
unsigned x;
int y;

#  define HAS_TYPE_INT(e) __builtin_types_compatible_p(typeof(e), int)

_Static_assert(HAS_TYPE_INT(x > 0), "relational operator");
_Static_assert(HAS_TYPE_INT(x <= y), "relational operator");
_Static_assert(HAS_TYPE_INT(x == y), "equality operator");
_Static_assert(HAS_TYPE_INT(x != 1.0), "equality operator");
_Static_assert(HAS_TYPE_INT(!x), "logical negation");
_Static_assert(HAS_TYPE_INT((x && y)), "logical and");
_Static_assert(HAS_TYPE_INT(x || y), "logical or");
_Static_assert(HAS_TYPE_INT((y, x > 0)), "comma operator");
_Static_assert(HAS_TYPE_INT(y ? x > 0 : y < 0), "conditional operator");

// systemd's DECIMAL_STR_MAX(typeof(x > 0))
_Static_assert(sizeof(typeof(x > 0)) == sizeof(int), "sizeof");
_Static_assert(sizeof(__typeof__(!x)) == sizeof(int), "sizeof");

// GCC's __builtin_types_compatible_p has type int, too
_Static_assert(
  HAS_TYPE_INT(__builtin_types_compatible_p(int, int)),
  "__builtin_types_compatible_p");

// other expressions of type __CPROVER_bool keep their type
__CPROVER_bool b;
__CPROVER_bool f(void);
struct s
{
  __CPROVER_bool m;
} s;

#  define HAS_TYPE_CPROVER_BOOL(e)                                             \
    __builtin_types_compatible_p(typeof(e), __CPROVER_bool)

_Static_assert(HAS_TYPE_CPROVER_BOOL(b), "__CPROVER_bool object");
_Static_assert(HAS_TYPE_CPROVER_BOOL(s.m), "__CPROVER_bool member");
_Static_assert(HAS_TYPE_CPROVER_BOOL(f()), "__CPROVER_bool function");
_Static_assert(HAS_TYPE_CPROVER_BOOL((__CPROVER_bool)x), "cast");
_Static_assert(HAS_TYPE_CPROVER_BOOL((__CPROVER_bool)1), "cast of constant");
_Static_assert(HAS_TYPE_CPROVER_BOOL((y, b)), "comma operator");
_Static_assert(HAS_TYPE_CPROVER_BOOL(b = x > 0), "assignment");
_Static_assert(HAS_TYPE_CPROVER_BOOL(y ? b : b), "conditional operator");
_Static_assert(HAS_TYPE_INT(y ? b : x > 0), "conditional operator");
#endif

int main(void)
{
#ifdef __GNUC__
  _Static_assert(HAS_TYPE_INT(({ x > 0; })), "statement expression");
  _Static_assert(
    HAS_TYPE_CPROVER_BOOL(({ b; })), "statement expression of __CPROVER_bool");

  __auto_type a = x > 0;
  _Static_assert(__builtin_types_compatible_p(typeof(a), int), "__auto_type");
#endif
  return 0;
}
