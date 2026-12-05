// __builtin_has_attribute for the attributes that the C front end records.
// GCC 15 gives the same results (GCC manual, "Other Built-in Functions").
struct sb
{
  char vol[16] __attribute__((__nonstring__));
  char last[64];
};

struct __attribute__((packed)) pk
{
  char c;
  int i;
};

struct al
{
  int i;
} __attribute__((aligned(16)));

struct sb s;
struct sb *ps = &s;
char plain[8];
__attribute__((nonstring)) char tagged[8];
extern char later[8];
char later[8] __attribute__((nonstring));
char *ptr __attribute__((nonstring));
signed char sc[4] __attribute__((nonstring));
unsigned char uc[4][2] __attribute__((nonstring));
typedef char nstr8[8];
nstr8 tdv __attribute__((nonstring));
__typeof__(tagged) copy;

int aligned_var __attribute__((aligned(16)));
_Alignas(8) int alignas_var;
struct pk pkv;
struct al alv;
extern int weak_var __attribute__((weak));
void nr(void) __attribute__((noreturn));
_Noreturn void nr2(void);
void returns(void);

// nonstring belongs to objects and members, not to their types
_Static_assert(__builtin_has_attribute(s.vol, nonstring), "member");
_Static_assert(__builtin_has_attribute(ps->vol, nonstring), "member");
_Static_assert(__builtin_has_attribute(*&s.vol, nonstring), "*& folded");
_Static_assert(!__builtin_has_attribute(s.last, nonstring), "member");
_Static_assert(!__builtin_has_attribute(s.vol[0], nonstring), "element");
_Static_assert(!__builtin_has_attribute(&s.vol[0], nonstring), "address");
_Static_assert(__builtin_has_attribute(tagged, __nonstring__), "object");
_Static_assert(__builtin_has_attribute(later, nonstring), "redeclared");
_Static_assert(!__builtin_has_attribute(plain, nonstring), "object");
_Static_assert(__builtin_has_attribute(ptr, nonstring), "pointer");
_Static_assert(__builtin_has_attribute(sc, nonstring), "signed char");
_Static_assert(__builtin_has_attribute(uc, nonstring), "2-dimensional");
_Static_assert(__builtin_has_attribute(tdv, nonstring), "typedef");
_Static_assert(!__builtin_has_attribute(nstr8, nonstring), "type");
_Static_assert(!__builtin_has_attribute(copy, nonstring), "typeof");

// the Linux kernel's __must_be_noncstr and __must_be_cstr
#define BUILD_BUG_ON_ZERO_MSG(e, msg)                                          \
  ((int)sizeof(struct { _Static_assert(!(e), msg); }))
#define must_be_noncstr(p)                                                     \
  BUILD_BUG_ON_ZERO_MSG(!__builtin_has_attribute(p, nonstring), "noncstr")
#define must_be_cstr(p)                                                        \
  BUILD_BUG_ON_ZERO_MSG(__builtin_has_attribute(p, nonstring), "cstr")
int checks = must_be_noncstr(s.vol) + must_be_cstr(s.last);

// aligned: an alignment of the object or member or of its type, given by
// the attribute or by _Alignas
_Static_assert(__builtin_has_attribute(aligned_var, aligned), "aligned");
_Static_assert(__builtin_has_attribute(aligned_var, aligned(16)), "16");
_Static_assert(!__builtin_has_attribute(aligned_var, aligned(8)), "8");
_Static_assert(__builtin_has_attribute(alignas_var, aligned(8)), "_Alignas");
_Static_assert(!__builtin_has_attribute(plain, aligned), "not aligned");
_Static_assert(__builtin_has_attribute(struct al, aligned(16)), "type");
_Static_assert(__builtin_has_attribute(alv, aligned), "object's type");
_Static_assert(!__builtin_has_attribute(int, aligned), "int");

_Static_assert(__builtin_has_attribute(struct pk, packed), "packed");
_Static_assert(__builtin_has_attribute(pkv, packed), "packed");
_Static_assert(!__builtin_has_attribute(struct sb, packed), "not packed");

_Static_assert(__builtin_has_attribute(weak_var, __weak__), "weak");
_Static_assert(!__builtin_has_attribute(aligned_var, weak), "not weak");

_Static_assert(__builtin_has_attribute(nr, noreturn), "noreturn");
_Static_assert(__builtin_has_attribute(nr2, noreturn), "_Noreturn");
_Static_assert(!__builtin_has_attribute(returns, noreturn), "returns");

int main(void)
{
  return 0;
}
