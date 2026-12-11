#include <assert.h>
#include <stdlib.h>
#include <string.h>

struct plan
{
  const char *name;
  int limit;
};

static int compare(const void *key, const void *element)
{
  return strcmp((const char *)key, ((const struct plan *)element)->name);
}

int main()
{
  static const struct plan plans[] = {
    {"basic", 10}, {"enterprise", 1000}, {"pro", 100}};

  const struct plan *found = bsearch(
    "pro", plans, sizeof(plans) / sizeof(plans[0]), sizeof(plans[0]), compare);
  assert(found == &plans[2]);
  assert(found->limit == 100);

  found = bsearch("basic", plans, 3, sizeof(plans[0]), compare);
  assert(found == &plans[0]);

  found = bsearch("enterprise", plans, 3, sizeof(plans[0]), compare);
  assert(found == &plans[1]);

  // the key is not in the array
  assert(bsearch("free", plans, 3, sizeof(plans[0]), compare) == NULL);
  // the array is empty
  assert(bsearch("pro", plans, 0, sizeof(plans[0]), compare) == NULL);
  return 0;
}
