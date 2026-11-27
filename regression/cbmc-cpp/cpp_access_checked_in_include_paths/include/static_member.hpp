// stands in for a library header: access checks used to be skipped in
// files whose path contains "/include/"
#pragma once
class counter
{
  static int secret()
  {
    return 1;
  }

public:
  int get() const
  {
    return 1;
  }
};

inline int peek(const counter &)
{
  // ill-formed on purpose ([class.access.general]/4): secret is private
  return counter::secret();
}
