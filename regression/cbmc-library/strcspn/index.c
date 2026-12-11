#include <stdio.h>
#include <string.h>

// the idiom that strips a trailing newline: the result is a valid index
// into the buffer as long as the buffer is zero-terminated
int main()
{
  char line[8];
  if(fgets(line, sizeof(line), stdin) == NULL)
    return 0;
  line[strcspn(line, "\n")] = '\0';
  return 0;
}
