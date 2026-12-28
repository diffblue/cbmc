// The C side: definitions with C types.

static unsigned counter;
void bump(void)
{
  ++counter;
}
unsigned get_counter(void)
{
  return counter;
}

unsigned opt_arg(const unsigned *p)
{
  return p ? *p + 1 : 0;
}

const unsigned *opt_ret(const unsigned *p, int null)
{
  return null ? 0 : p;
}

struct pair
{
  unsigned x;
  unsigned char y;
};
unsigned pair_sum(struct pair p)
{
  return p.x + p.y;
}
struct pair pair_make(unsigned x)
{
  struct pair p = {x, 1};
  return p;
}

unsigned twice(unsigned x)
{
  return 2 * x;
}

enum color
{
  RED,
  GREEN,
  BLUE
};
enum color next_color(enum color c)
{
  return c == BLUE ? RED : c + 1;
}
