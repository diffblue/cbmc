enum flags
{
  FIRST = 1,
  SECOND = 2
};

struct s
{
  enum flags f;
  int i;
};

// The member f and the second element are zero-initialized.
struct s global = {.i = 1};
enum flags global_array[2] = {FIRST};

int main(void)
{
  enum flags x = FIRST, y = SECOND;
  int r = 0;

  // Tests for truth compare with zero, which is not an enumerator.
  if(x)
    ++r;
  if(!x)
    ++r;
  while(!y)
    ;
  r += x && y;
  r += x || y;
  r += x ? 1 : 2;
  __CPROVER_assert(x, "x is not zero");

  struct s local = {.i = 1};
  enum flags local_array[2] = {SECOND};

  return r + local.i + global.i + global_array[0] + local_array[0];
}
