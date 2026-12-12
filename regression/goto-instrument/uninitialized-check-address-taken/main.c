#include <string.h>

void init(int *p)
{
  *p = 1;
}

void copy_to(int v, int *p)
{
  *p = v;
}

int main(int argc, char **argv)
{
  // initialized through a pointer
  int through_pointer;
  init(&through_pointer);
  int sum = through_pointer;

  char buffer[8];
  memset(buffer, 0, sizeof(buffer));
  sum = buffer[2];

  // initialized through a pointer on one path only
  int on_one_path;
  if(argc > 1)
    init(&on_one_path);
  sum = on_one_path;

  // read before its address is taken
  int read_before;
  sum = read_before;
  init(&read_before);

  // the same instruction reads an uninitialized variable and takes the
  // address of another one, which is initialized on the paths that read it
  int not_initialized;
  int target;
  if(argc > 2)
    copy_to(not_initialized, &target);
  if(argc > 2)
    sum = target;

  return sum;
}
