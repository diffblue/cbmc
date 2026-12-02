// The elements of a taken __if_not_exists are compiled.
int main()
{
  int a[2] = {__if_not_exists(absent){
    undeclared_variable,
  } 1};
  return a[0];
}
