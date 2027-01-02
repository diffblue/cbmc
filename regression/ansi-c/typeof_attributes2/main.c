// GCC attributes directly after a typeof specifier, as in systemd's
// _alias_(x), which is typeof(x) __attribute__((alias(#x))).
#ifdef __GNUC__
int f(int x)
{
  return x;
}

typeof(f) __attribute__((alias("f"))) g1;
typeof(f) __attribute__((alias("f"))) g2, g3;
__typeof__(int) __attribute__((aligned(16))) v1;
const typeof(int) __attribute__((aligned(16))) v2 = 1;
typeof(int) __attribute__((aligned(16))) static v3;
typeof(int) __attribute__((aligned(16))) const __attribute__((unused)) v4 = 1;
typeof(int) __attribute__((aligned(16))) v5, v6;

struct packed_member
{
  char c;
  typeof(int) __attribute__((packed)) i;
};

void h(typeof(int) __attribute__((unused)) a)
{
}

_Static_assert(__alignof__(v1) == 16, "typeof(int) aligned(16)");
_Static_assert(__alignof__(v2) == 16, "const typeof(int) aligned(16)");
_Static_assert(__alignof__(v3) == 16, "typeof(int) aligned(16) static");
_Static_assert(__alignof__(v4) == 16, "typeof(int) aligned(16) const");
_Static_assert(__alignof__(v6) == 16, "second declarator");
_Static_assert(sizeof(struct packed_member) == 5, "typeof(int) packed");
#endif

int main(void)
{
  return 0;
}
