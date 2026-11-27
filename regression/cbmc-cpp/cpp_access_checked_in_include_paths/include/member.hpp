// stands in for a library header: access checks used to be skipped in
// files whose path contains "include"
#pragma once
class counter
{
  int value = 0;

public:
  int get() const
  {
    return value;
  }
};

inline int peek(const counter &c)
{
  // ill-formed on purpose ([class.access.general]/4): value is private
  return c.value;
}
