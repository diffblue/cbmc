#include <stdio.h>
#include <stdlib.h>

int main()
{
  char buffer[16] = "fixedcontent12";
  size_t n = 0;
  __CPROVER_assume(n <= 16);
  // within the buffer, and with nothing to write
  fwrite(buffer, 1, 16, stdout);
  fwrite(buffer, 4, 4, stdout);
  fwrite(buffer, 1, n, stdout);
  fwrite(NULL, 0, 4, stdout);
  fwrite(NULL, 4, 0, stdout);
  return 0;
}
