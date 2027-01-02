// GCC and Clang permit initializing a flexible array member of a union
// object that is not nested in another object. As the object is then larger
// than its type, this would require a type change, as done for structures
// with flexible array members, which is not implemented for unions.

union U
{
  int n;
  int flexible_array_member[];
};

union U u = {.flexible_array_member = {1, 2}};
