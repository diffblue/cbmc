/// \file
/// Regression for newline placement in the fgets library models.

#include <assert.h>
#include <stdio.h>
#include <string.h>

#ifdef FORTIFIED
char *__fgets_chk(char *, __CPROVER_size_t, int, FILE *);
#  define READ_LINE(buffer, size)                                              \
    __fgets_chk(buffer, sizeof(buffer), size, stdin)
#else
#  define READ_LINE(buffer, size) fgets(buffer, size, stdin)
#endif

int main(void)
{
  char buffer[8] = {'x', 'x', 'x', 'x', 'x', 'x', 'x', 'x'};
  if(READ_LINE(buffer, sizeof(buffer)))
  {
    char *newline = strchr(buffer, '\n');
    assert(newline == NULL || newline[1] == '\0');
    // Expected to fail: a line can contain a newline or end at EOF.
    assert(newline == NULL);
    assert(newline != NULL);
    // Expected to fail: an embedded NUL does not stop reading.
    assert(buffer[0] != '\0' || buffer[1] != '\n' || buffer[2] != '\0');
  }

  char tiny[1] = {'x'};
  if(READ_LINE(tiny, 1))
    assert(tiny[0] == '\0');

  char unchanged[1] = {'x'};
  READ_LINE(unchanged, 0);
  assert(unchanged[0] == 'x');
}
