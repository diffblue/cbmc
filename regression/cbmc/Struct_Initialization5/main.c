struct X {
  int y;
};

struct Y {
  struct X x;
};

struct X nondet_struct_X(void);

int main()
{
  struct X foo1 = nondet_struct_X();
  struct Y foo2;

  foo2=(struct Y){ foo1 };

  assert(foo2.x.y==foo1.y);
}
