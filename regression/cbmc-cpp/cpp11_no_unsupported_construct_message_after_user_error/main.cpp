// An unknown name after a call of a function template: the error is the only
// message.
template <class T>
void g(T)
{
}
void f()
{
  g(1);
  undefined_function();
}
