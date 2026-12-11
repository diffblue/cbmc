#include <assert.h>
#include <stdio.h>
#include <string.h>

int main()
{
  char result[16];
  int bytes = sprintf(result, "x=%d;%s", 42, "ab");
  assert(bytes == 7);
  assert(strcmp(result, "x=42;ab") == 0);
  return 0;
}
