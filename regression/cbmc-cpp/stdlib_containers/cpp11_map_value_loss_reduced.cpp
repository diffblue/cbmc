// Reduced (valgrind-clean, UBSan-clean) from a std::map program that
// stores m[1] = 42 and checks m[1] == 42, to 3 cooperating shapes from
// libstdc++'s map machinery:
//  1. membuft = __aligned_membuf: `alignas(int) char` storage, which
//     is laid out with sizeof 4, not 1 (see
//     cpp11_alignas_member_layout), so that the store through the pairt
//     lens is in bounds and the load reads the stored value.
//  2. comparet : emptyt = _Rb_tree's less/binary_function pair; the
//     implicitly defined copy assignment of the empty-base-only class
//     assigns the empty base subobject.
//  3. the iterator's operator* returning a reference through a
//     static_cast<pairt *>(void-pointer-to-membuf), libstdc++'s
//     _M_valptr() pattern.
//
// N5008 [dcl.align], [expr.sizeof]/2 (layout); [class.copy.assign]/12
// (base subobject assignment).  g++/clang++ accept, static_assert
// sizeof(membuft)==sizeof(int), and verify at runtime.
extern "C" void __CPROVER_assert(bool, const char *);

struct pairt
{
  int second;
};

struct emptyt
{
};

struct comparet : emptyt
{
};

struct membuft
{
  alignas(int) char storage;
};

comparet global_compare;
membuft global_buf;
void *buf_ptr;

struct iteratort
{
  pairt &operator*()
  {
    buf_ptr = &global_buf;
    return *static_cast<pairt *>(buf_ptr);
  }
};

struct mapt
{
  int &operator[](int)
  {
    comparet cmp;
    iteratort it;
    cmp = global_compare;
    return (*it).second;
  }
};

int main()
{
  mapt m;
  m[1] = 42;
  __CPROVER_assert(m[1] == 42, "stored value survives");
  return 0;
}
