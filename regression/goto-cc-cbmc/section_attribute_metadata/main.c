// The section that a section attribute places a function or an object in is
// recorded in the symbol's type, which goto binaries keep.

extern int declared_first;
int declared_first __attribute__((section(".data..read_mostly"))) = 1;

int defined_first __attribute__((section(".data..ro_after_init"))) = 2;
extern int defined_first;

__attribute__((section(".init.text"))) int prototype_only(void);
int prototype_only(void)
{
  return 3;
}

static int forward_declared(void);
__attribute__((section(".ref.text"))) static int forward_declared(void)
{
  return 4;
}

// the initializer determines the size of the array, and thus its type
const char interp[] __attribute__((section(".interp"))) = "/lib/ld.so";

// typeof yields the type without the section
static __typeof__(declared_first) typeof_copy;

int main(void)
{
  static int block_scope __attribute__((section(".data..once")));
  block_scope = typeof_copy;
  return declared_first + defined_first + prototype_only() +
         forward_declared() + block_scope + interp[0];
}
