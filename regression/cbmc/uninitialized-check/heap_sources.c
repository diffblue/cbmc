#include <stdlib.h>
#include <string.h>

int main(void)
{
  // pointers to memory that the callee has initialized
  const char *s = getenv("X");
  char c = s ? *s : 0;
  const char *t = strchr("abc", 'b');
  char d = *t;
  int *q = calloc(1, sizeof(int));
  int e = q ? *q : 0;

  // memory that nothing has written
  int *p = malloc(sizeof(int));
  int f = p ? *p : 0;

  return c + d + e + f;
}
