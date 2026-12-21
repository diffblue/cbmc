// A namespace-scope reference-to-pointer with a PARENTHESIZED
// initializer (`void *&child(__left_);`, direct-initialization per
// N5008 [dcl.init.general]/15.1).  The parenthesized form is ambiguous
// between a function declaration and a direct-initializer until name
// lookup shows that `__left_` is a variable ([dcl.ambig.res]/1); losing
// the declarator's pointer level gives "invalid implicit conversion from
// 'void *' to 'void'" (any T*& is affected; plain T& and the `= init`
// spelling are not).  Distilled from libc++'s
// __tree::__insert_unique (std::set::insert), which writes the new node
// through exactly such a reference (`__node_base_pointer& __child`).
// g++/clang++ accept and verify at runtime.
extern "C" void __CPROVER_assert(bool, const char *);

void *__left_;
void *&child(__left_);
int g = 42;

int main()
{
  child = &g;
  __CPROVER_assert(*static_cast<int *>(__left_) == 42, "through global ref");
}
