// the line marker makes the classes those of a system header, as in a
// preprocessed translation unit using LLVM's llvm/IR/ConstantFolder.h
# 1 "/usr/include/cbmc-test/folder.h" 3
struct value
{
};
struct constant : value
{
  int k = 3;
};
struct folder_base
{
  virtual value *create(constant *c) const
  {
    return nullptr;
  }
};
struct folder : folder_base
{
  // a covariant override
  constant *create(constant *c) const override
  {
    return c;
  }
};
# 27 "main.cpp"
extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  folder f;
  constant c;
  const folder_base &b = f;
  __CPROVER_assert(b.create(&c) == &c, "covariant override");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
