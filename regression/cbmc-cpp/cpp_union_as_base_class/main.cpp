union U
{
  int x;
};

// ill-formed on purpose ([class.derived.general]/2, [class.union.general]/1):
// a union is not a class type that can be a base
struct D : U
{
  int y;
};

int main()
{
  D d;
  d.y = 1;
  return d.y;
}
