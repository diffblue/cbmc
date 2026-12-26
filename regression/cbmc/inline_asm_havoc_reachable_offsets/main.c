// Inline assembly that is not modeled may store in the pointers it can reach
// a pointer to any position within the objects it can reach (pointer
// arithmetic, interior pointers), as long as an object of the pointer's
// target type fits at that position.
int a[4];
int *gp = &a[0];

struct S
{
  int x;
  int y;
} s;
int *ip = &s.x;

struct node
{
  int data;
  struct node *next;
} n1, n2;
struct node *head = &n1;

int main(void)
{
  n1.next = &n2;
  asm volatile("cli" ::: "memory");
  __CPROVER_assert(gp != &a[1], "pointer arithmetic");   // fails
  __CPROVER_assert(ip != &s.y, "interior pointer");      // fails
  __CPROVER_assert(gp != &a[3] + 1, "one past the end"); // holds (assumed)
  if(gp != 0)
    *gp = 1; // no dereference failure
  __CPROVER_assert(
    head == 0 || head == &n1 || head == &n2, "start of a node"); // holds
  if(head != 0)
    head->data = 1; // no dereference failure
  return 0;
}
