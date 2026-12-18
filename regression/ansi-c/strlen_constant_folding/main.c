#include <string.h>

// GCC and Clang treat strlen as a built-in function and evaluate it at
// compile time when its argument is a string literal, also where a constant
// is required.
_Static_assert(strlen("abc") == 3, "static assertion");
_Static_assert(strlen("abc" + 1) == 2, "constant offset");

enum
{
  N = strlen("abcd")
};

// the Linux kernel's drivers/firmware/xilinx/zynqmp-debug.c
struct pm_api_info
{
  int api_id;
  char api_name[50];
  char api_name_len;
};

#define PM_API(id) {id, #id, strlen(#id)}
static struct pm_api_info pm_api_list[] = {PM_API(1), PM_API(22)};

static const size_t length = strlen("hello");

int main(int argc, char *argv[])
{
  (void)argv;
  switch(argc)
  {
  case strlen("a"):
    return N == 4 && pm_api_list[1].api_name_len == 2 && length == 5 ? 0 : 1;
  default:
    return 1;
  }
}
