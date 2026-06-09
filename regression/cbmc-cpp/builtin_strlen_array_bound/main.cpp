// The C++ front end also folds __builtin_strlen of a string literal at a
// constant offset, so that the result can be an array bound
char buf[__builtin_strlen("hello" + 1)];

int main()
{
  __CPROVER_assert(sizeof(buf) == 4, "folded");
}
