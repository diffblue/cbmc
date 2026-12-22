// Inline assembly that is not modeled may change memory whose address CBMC
// does not know: the objects behind pointers whose targets are unknown (here:
// returned by functions without a body), and memory at integer addresses (such
// as memory-mapped registers).
void *malloc(__CPROVER_size_t);
int *ext(void);

struct node
{
  struct node *next;
  int data;
};
struct node *ext_node(void);

const int *ext_const(void);

int *gp;
struct node *gn;
const int *cp;

#define REG (*(volatile int *)0x1000)

int main(void)
{
  gp = ext();
  gn = ext_node();
  cp = ext_const();
  int v = *cp;
  int *lp = ext(); // its address is not taken
  *gp = 1;
  gn->data = 2;
  *lp = 3;
  REG = 4;
  asm volatile("cli" ::: "memory");
  __CPROVER_assert(*gp == 1, "unknown target of a static");        // fails
  __CPROVER_assert(gn->data == 2, "unknown target, struct");       // fails
  __CPROVER_assert(*lp == 3, "unknown target of a local");         // holds
  __CPROVER_assert(REG == 4, "integer address, memory clobber");   // fails
  __CPROVER_assert(*cp == v, "unknown target of a const pointer"); // fails

  *gp = 1;
  asm volatile("cli" : : "r"(gp + 1));
  __CPROVER_assert(*gp == 1, "unknown target of an operand"); // fails

  REG = 4;
  asm volatile("cli" : : "r"((int *)0x2000));
  __CPROVER_assert(REG == 4, "integer address of an operand"); // fails

  // a pointer read from memory that was not written
  int **pp = malloc(sizeof(int *));
  __CPROVER_assume(pp != 0);
  asm volatile("cli" : : "r"(*pp));
  return 0;
}
