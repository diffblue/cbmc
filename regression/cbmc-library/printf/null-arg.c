#include <stdio.h>
#include <string.h>

int main()
{
  const char *found = strchr("abc", '=');
  // found is NULL
  printf("%s\n", found);
  return 0;
}
