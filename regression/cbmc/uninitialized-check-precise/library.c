#include <string.h>

void use(int);
// no body: may write through a pointer to non-const, not through one to
// const
void external_init(int *);
void external_read(const int *);

int one(void)
{
  return 1;
}

int main()
{
  // initialized by library models, which write with __CPROVER_array_set,
  // __CPROVER_array_replace and __CPROVER_array_copy
  int set;
  memset(&set, 0, sizeof(set));
  use(set);

  int copied;
  int source = 3;
  memcpy(&copied, &source, sizeof(copied));
  use(copied);

  struct
  {
    int a;
    int b;
  } member_set;
  memset(&member_set.b, 0, sizeof(member_set.b));
  use(member_set.b);

  // initialized by a function without a body
  int external;
  external_init(&external);
  use(external);

  // a function call that writes through a pointer
  int through_pointer;
  int *p = &through_pointer;
  *p = one();
  use(through_pointer);

  // not initialized
  int read_only;
  external_read(&read_only);
  use(read_only);

  return 0;
}
