// Per [dcl.init.general]/9.2: value-initialization of an array member via T()
// in a constructor's member-initializer list zero-initializes each
// element.  Arrays are not assignable ([expr.assign]), so this is
// element-wise initialization, not an assignment to the array lvalue.
//
// This pattern is used by MSVC's <xstring> for the SSO buffer:
//   union _Bxty {
//     value_type _Buf[_BUF_SIZE];
//     pointer _Ptr;
//     inline _Bxty() noexcept : _Buf() {}
//     ...
//   };

struct has_array
{
  int arr[4];
  has_array() : arr()
  {
  }
};

struct has_array_char
{
  char buf[16];
  has_array_char() : buf()
  {
  }
};

int main()
{
  has_array h;
  __CPROVER_assert(h.arr[0] == 0, "int array value-init: [0]");
  __CPROVER_assert(h.arr[1] == 0, "int array value-init: [1]");
  __CPROVER_assert(h.arr[3] == 0, "int array value-init: [3]");

  has_array_char hc;
  __CPROVER_assert(hc.buf[0] == 0, "char array value-init: [0]");
  __CPROVER_assert(hc.buf[15] == 0, "char array value-init: [15]");
  return 0;
}
