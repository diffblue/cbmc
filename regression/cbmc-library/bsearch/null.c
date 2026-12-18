#include <stdlib.h>
#include <string.h>

static int compare(const void *key, const void *element)
{
  return *(const int *)key - *(const int *)element;
}

int main()
{
  static const int values[] = {1, 3, 5, 7};
  int key = 4;
  const int *found = bsearch(&key, values, 4, sizeof(int), compare);
  // not found: the result is NULL
  return *found;
}
