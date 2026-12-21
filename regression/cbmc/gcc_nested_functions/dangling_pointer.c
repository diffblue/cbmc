// Calling a nested function through a pointer after the enclosing function has
// returned is undefined behaviour in GCC (the trampoline and the variables are
// gone).
int (*saved)(void);

void setup(int v)
{
  int x = v;

  int get(void)
  {
    return x;
  }

  saved = get;
}

int main(void)
{
  setup(5);
  return saved();
}
