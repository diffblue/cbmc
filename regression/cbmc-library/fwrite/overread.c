#include <stdio.h>

int main()
{
  char buffer[16] = "fixedcontent12";
  // writes 20 bytes from a 16 byte buffer
  fwrite(buffer, 1, 20, stdout);
  return 0;
}
