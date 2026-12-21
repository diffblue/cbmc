// Per [expr.new]/24 and [expr.delete]/5: for a non-array new of
// class type T(args), the constructor is invoked on the newly
// allocated object, and delete invokes the destructor.  For the
// array form, `new T[N]` runs T's default constructor for each of
// the N elements and `delete[]` runs N destructors.
//
// This test exercises the default-initialising array-new form, not
// the braced-init-list form `new T[N]{...}`.

struct counted
{
  static int ctor_count;
  static int dtor_count;
  int v;
  counted() : v(0)
  {
    ++ctor_count;
  }
  ~counted()
  {
    ++dtor_count;
  }
};

int counted::ctor_count = 0;
int counted::dtor_count = 0;

int main()
{
  counted *arr = new counted[3];
  __CPROVER_assert(
    counted::ctor_count == 3, "array new ran default ctor 3 times");
  delete[] arr;
  __CPROVER_assert(
    counted::dtor_count == 3, "array delete[] ran 3 destructors");
  return 0;
}
