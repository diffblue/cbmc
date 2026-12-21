// Outside constant expressions __builtin_constant_p of the parameter of an
// inline function is 0 without optimisation and 1 with -O2 (gcc 15 and clang
// 21), in each of the contexts below.  The answer must keep both values
// through type checking: the C front end must not fold it.
struct S
{
  int a;
  int b : 3;
};
struct O
{
  char a[4];
};
int g;

static inline int assignment(int x)
{
  int r = __builtin_constant_p(x);
  return r;
}
static inline int condition(int x)
{
  return __builtin_constant_p(x) ? 1 : 0;
}
static inline int negation(int x)
{
  return !__builtin_constant_p(x);
}
static inline int conversion(int x)
{
  return (char)__builtin_constant_p(x);
}
static inline int boolean(int x)
{
  _Bool b = __builtin_constant_p(x);
  return b;
}
static inline int product(int x)
{
  return __builtin_constant_p(x) * 3;
}
static inline int selection(int x)
{
  switch(__builtin_constant_p(x))
  {
  case 1:
    return 1;
  default:
    return 0;
  }
}
static inline int omitted_operand(int x)
{
  return __builtin_constant_p(x) ?: 5;
}
static inline int aggregate(int x)
{
  int a[2] = {__builtin_constant_p(x), 7};
  return a[0];
}
static inline int compound_assignment(int x)
{
  int y = 0;
  y += __builtin_constant_p(x);
  return y;
}
static inline int comma(int x)
{
  return (g, __builtin_constant_p(x));
}
static inline int shift(int x)
{
  return __builtin_constant_p(x) << 2;
}
static inline int floating(int x)
{
  double d = __builtin_constant_p(x);
  return d > 0.5;
}
static inline int pointer(int x)
{
  int *p = __builtin_constant_p(x) ? &g : 0;
  return p != 0;
}
static inline int choose(int x)
{
  return __builtin_choose_expr(1, __builtin_constant_p(x), 0);
}
static inline int generic(int x)
{
  return _Generic(0, int: __builtin_constant_p(x));
}
static inline int offset(int x)
{
  return __builtin_offsetof(struct O, a[__builtin_constant_p(x)]);
}
static inline int statement_expression(int x)
{
  return ({ __builtin_constant_p(x); });
}
static inline int bit_field(int x)
{
  struct S s;
  s.b = __builtin_constant_p(x);
  return s.b;
}

#define CHECK(f, v0, v2)                                                       \
  {                                                                            \
    int r = f(3);                                                              \
    __CPROVER_assert(r != v0, #f " may be " #v0);                              \
    __CPROVER_assert(r != v2, #f " may be " #v2);                              \
  }

int main(void)
{
  CHECK(assignment, 0, 1)
  CHECK(condition, 0, 1)
  CHECK(negation, 1, 0)
  CHECK(conversion, 0, 1)
  CHECK(boolean, 0, 1)
  CHECK(product, 0, 3)
  CHECK(selection, 0, 1)
  CHECK(omitted_operand, 5, 1)
  CHECK(aggregate, 0, 1)
  CHECK(compound_assignment, 0, 1)
  CHECK(comma, 0, 1)
  CHECK(shift, 0, 4)
  CHECK(floating, 0, 1)
  CHECK(pointer, 0, 1)
  CHECK(choose, 0, 1)
  CHECK(generic, 0, 1)
  CHECK(offset, 0, 1)
  CHECK(statement_expression, 0, 1)
  CHECK(bit_field, 0, 1)
  return 0;
}
