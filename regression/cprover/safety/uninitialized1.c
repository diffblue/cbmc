int printf(const char *, ...);
int atoi(const char *);
int main(int argc, char **argv)
{
  struct
  {
    int id;
    int flags;
  } rec;
  rec.id = 1;
  printf("%d %d\n", rec.id, rec.flags); // flags uninitialized

  struct
  {
    int id;
    int flags;
  } rec2 = {0, 0};
  rec2.id = 2;
  printf("%d %d\n", rec2.id, rec2.flags); // fine

  int n = argc, mode;
  if(n > 64)
    mode = 2;
  else if(n > 0)
    mode = 1;
  printf("%d\n", mode); // may be uninitialized

  int mode2;
  if(n > 64)
    mode2 = 2;
  else
    mode2 = 0;
  printf("%d\n", mode2); // fine

  int vals[8];
  int vals2[8] = {0};
  int idx = n & 7;
  printf("%d\n", vals[idx]);  // uninitialized
  printf("%d\n", vals2[idx]); // fine

  int x;
  int *p = &x;
  *p = 1;
  printf("%d\n", x); // fine, written through pointer
  return 0;
}
