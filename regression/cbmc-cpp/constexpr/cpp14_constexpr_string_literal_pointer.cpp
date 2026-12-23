// N5008 [expr.const], [dcl.constexpr]/3 (C++14: loops and assignments in a
// constexpr function): a constexpr function may walk a string literal through
// a pointer -- [expr.add]/4 pointer arithmetic, [expr.unary.op]/1 `*p',
// [expr.post.incr]/[expr.pre.incr] `p++'/`++p'.  Constant evaluation has to
// track a pointer into a string literal (`&"abc"[0]') together with its index
// and move it: `++p; return *p' returns the character AFTER the increment,
// and `while(*p++) ++n' counts the characters, so
// `static_assert(len("abc") == 3)' holds.
extern "C" void __CPROVER_assert(bool, const char *);

constexpr int len(const char *p)
{
  int n = 0;
  while(*p++)
    ++n;
  return n;
}
constexpr int len2(const char *p)
{
  int n = 0;
  while(p[n])
    ++n;
  return n;
}
constexpr int deref_inc(const char *p)
{
  ++p;
  return *p;
}
constexpr int post_inc(const char *p)
{
  return *p++;
}
constexpr int skip(const char *p, int k)
{
  p += k;
  return *p;
}
constexpr int last(const char *p)
{
  const char *q = p;
  while(*q)
    ++q;
  --q;
  return *q;
}
constexpr const char *s = "hello";

static_assert(len("abc") == 3, "len");
static_assert(len(s) == 5, "len via constexpr pointer");
static_assert(len2("abcd") == 4, "len2");
static_assert(deref_inc("abc") == 'b', "++p; *p");
static_assert(post_inc("abc") == 'a', "*p++");
static_assert(skip("abcdef", 4) == 'e', "p += k");
static_assert(last("xyz") == 'z', "walk to the end and back");
static_assert(len("") == 0, "empty");

int main()
{
  constexpr int n = len("four");
  static_assert(n == 4, "block scope");
  int r = n;
  __CPROVER_assert(r == 4, "folded value at run time");
  __CPROVER_assert(r == 5, "WRONG (must FAIL)");
}
