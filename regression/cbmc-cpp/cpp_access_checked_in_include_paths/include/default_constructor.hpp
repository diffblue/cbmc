// stands in for a library header: access checks used to be skipped in
// files whose path contains "/include/"
#pragma once
class element
{
  element()
  {
  }

public:
  int v = 0;
};

struct holder
{
  element e[2];
  // ill-formed on purpose ([class.base.init]/9, [class.access.general]/4):
  // element's default constructor is private
  holder()
  {
  }
};
