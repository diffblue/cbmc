#include "pass_by_value_stub.h"

struct base
{
  explicit base(const irep_idt &id);
};

struct derived : base
{
  using base::base;
};

void make()
{
  derived d{irep_idt{}};
}
