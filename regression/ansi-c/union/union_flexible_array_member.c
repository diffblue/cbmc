// C11 6.7.2.1 §18 allows flexible array members in structures, but not in
// unions. GCC (since version 15) and Clang (since version 19) accept them in
// unions as an extension.

union
{
  char flexible_array_member[];
};
