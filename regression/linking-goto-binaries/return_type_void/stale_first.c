// declares f with return type void, f is called before main.c is linked
void f(void);

void first(void)
{
  f();
}
