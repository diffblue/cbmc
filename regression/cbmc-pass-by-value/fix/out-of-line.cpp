#include "pass_by_value_stub.h"

struct S
{
  void m(const irep_idt &in_class);
};

void S::m(const irep_idt &out_of_line)
{
}
