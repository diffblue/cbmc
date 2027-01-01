enum ts { Ax, Bx, Cx=(Bx<<1)>>1 };

enum ts nondet_enum_ts(void);

int main(void)
{
  enum ts token = nondet_enum_ts();

  if(token!=Bx) token=Bx;

  assert(token==Cx);

  return 1;
}
