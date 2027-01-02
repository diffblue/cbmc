// N5008 [dcl.link]/1: functions, variables and function types have a
// language linkage, which determines how their names are represented (Note
// 1) and which declarations denote the same entity ([dcl.link]/6-7); a
// function with C language linkage that a C++ translation unit defines is
// still C++ code.  [basic.start.main]/2-3: the type of main has C++ language
// linkage, and main is not declared in a linkage-specification.
extern "C" int g(int x)
{
  return x;
}
extern "C"
{
  int h(int y)
  {
    return y;
  }
  int v = 1;
}
int main()
{
  return g(v) + h(v);
}
