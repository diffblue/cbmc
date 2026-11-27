#include <assert.h>
#include <stdlib.h>
#include <string.h>

// The padding bits of an object of type _BitInt(N) are not part of its value
// (C23 6.2.6.2). memcpy and unions can set them to anything.

typedef unsigned _BitInt(37) u37;
typedef _BitInt(37) s37;

union U
{
  unsigned long long raw;
  u37 u;
  s37 s;
};

struct S
{
  u37 u;
  unsigned long long bf : 50;
  long long sbf : 50;
  unsigned _BitInt(37) ubf : 30;
};

static unsigned long long to_ull(u37 x)
{
  return x;
}

static int is_max(u37 x)
{
  return x == 0x1fffffffffULL;
}

int main(void)
{
  const unsigned long long max = 0x1fffffffffULL; // 2^37 - 1
  unsigned char ones[16];
  memset(ones, 0xff, sizeof(ones));

  // value 2^37 - 1, all padding bits set
  u37 n;
  memcpy(&n, ones, sizeof(n));
  unsigned long long m = n;
  assert(m == max);
  assert(m == n);
  assert(n == m);
  assert(!(m != n));
  assert(n <= m && n >= m);
  u37 k = max; // no padding bits set
  assert(n == k);
  assert(!(n != k));
  assert(n == (u37)max);
  unsigned _BitInt(40) w = max;
  assert(n == w);
  assert(is_max(n));
  assert(to_ull(n) == max);

  // conversions to other types
  assert((unsigned long long)n == max);
  assert((long long)n == (long long)max);
  assert((unsigned)n == 0xffffffffu);
  assert((double)n == 137438953471.0);
  assert((unsigned _BitInt(40))n == max);

  // arithmetic in which padding bits would change the result
  assert(n / 2 == max / 2);
  assert(n >> 1 == max >> 1);
  assert(n % 1000 == max % 1000);
  assert(n + 1 == 0);
  {
    u37 t = n;
    t /= 2;
    assert(t == max / 2);
    t = n;
    t >>= 1;
    assert(t == max >> 1);
    t = n;
    t++;
    assert(t == 0);
  }

  // assignments to bit-fields
  {
    struct S s = {0};
    s.bf = n;
    assert(s.bf == max);
    s.bf = 0;
    s.bf += n;
    assert(s.bf == max);
    s.ubf = n;
    assert(s.ubf == 0x3fffffff);
  }

  // union members
  {
    union U un;
    un.raw = ~0ULL; // value 2^37 - 1 (u) or -1 (s), all padding bits set
    assert(un.u == max);
    assert(un.u == m);
    assert(un.u == k);
    assert(un.s == -1);
    assert((long long)un.s == -1);

    un.raw = 0xffffffe000000000ULL; // value 0, all padding bits set
    assert(un.u == 0);
    assert(un.u == (u37)0);
    assert(!un.u);
    assert(un.u ? 0 : 1);
    int arr[2] = {1, 2};
    assert(arr[un.u] == 1);
    switch(un.u)
    {
    case 0:
      break;
    default:
      assert(0);
    }

    un.raw = 0x0000001000000000ULL; // value -2^36, no padding bits set
    long long l = un.s;
    assert(l == -(1LL << 36));
    assert(l == un.s);
    assert(un.s == (s37) - (1LL << 36));
    assert(un.s < 0);
    assert(un.s / 2 == -(1LL << 35));
    struct S s = {0};
    s.sbf = un.s;
    assert(s.sbf == -(1LL << 36));
  }

  // struct members, arrays, loads through pointers
  {
    struct S s;
    memcpy(&s.u, ones, sizeof(s.u));
    assert(s.u == m);
    assert(s.u == k);
    u37 a[2];
    memcpy(&a[0], ones, sizeof(a[0]));
    memcpy(&a[1], ones, sizeof(a[1]));
    assert(a[0] == a[1]);
    assert(a[1] == k);
    u37 *p = &a[1];
    assert(*p == m);
    u37 *h = malloc(sizeof(u37));
    if(h)
    {
      memset(h, 0xff, sizeof(*h));
      assert(*h == m);
      free(h);
    }
  }

  // other widths
  {
    unsigned _BitInt(1) u1;
    memcpy(&u1, ones, sizeof(u1));
    assert(u1 == 1);
    assert((int)u1 == 1);
    _BitInt(2) s2;
    memcpy(&s2, ones, sizeof(s2));
    assert(s2 == -1);
    assert(s2 == (_BitInt(2)) - 1);
    unsigned _BitInt(65) u65, k65 = 0;
    memcpy(&u65, ones, sizeof(u65));
    k65 = ~k65;
    assert(u65 == k65);
    assert((unsigned long long)u65 == ~0ULL);
    assert((unsigned long long)(u65 >> 1) == ~0ULL);
    assert(u65 + 1 == 0);
  }

  return 0;
}
