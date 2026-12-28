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

struct pair
{
  unsigned x;
  unsigned char y;
};
struct pair pair_make(unsigned x)
{
  struct pair p = {x, 1};
  return p;
}

struct callback
{
  int (*f)(void);
  int n;
};
static int made;
struct callback make_callback(void)
{
  ++made;
  struct callback c = {0, 2};
  return c;
}
int get_made(void)
{
  return made;
}
