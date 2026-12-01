struct s
{
  int a;
  char row[3][4];
};

static struct s x[2];

int main(void)
{
  unsigned n;
  __CPROVER_assume(n < 2);

  // byte offset n * 16 + 8 into x: x[n].row[1][0], not x[0].row[1][n * 16]
  char *d = x[n].row[1];
  d[0] = 'i';
  __CPROVER_assert(x[n].row[1][0] == 'i', "x[n].row[1][0] written");
  return 0;
}
