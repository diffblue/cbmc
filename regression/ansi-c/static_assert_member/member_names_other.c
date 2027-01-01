struct S
{
  struct
  {
    int a;
  };
};

struct P
{
  char c;
  int i;
};

extern struct S s;
extern struct P p;
int get_a(void);
int get_i(void);

int main(void)
{
  s.a = 1;
  p.i = 2;
  return get_a() + get_i() - 3;
}
