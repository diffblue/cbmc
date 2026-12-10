#include <stdlib.h>

struct node
{
  struct node *next;
  int data;
};

struct node *head;

int main()
{
  struct node *a = malloc(sizeof(struct node));
  a->next = malloc(sizeof(struct node));
  head = a;
#ifdef __GNUC__
  asm volatile("unmodeled_instruction" ::: "memory");
#else
  __asm { unmodeled_instruction }
#endif
  struct node *second = head->next;
  return second != 0;
}
