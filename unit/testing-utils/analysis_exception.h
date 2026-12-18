/// Author: Diffblue Ltd.

/// \file
/// Catch matcher for analysis_exceptiont

#ifndef CPROVER_TESTING_UTILS_ANALYSIS_EXCEPTION_H
#define CPROVER_TESTING_UTILS_ANALYSIS_EXCEPTION_H

#include <testing-utils/use_catch.h>

#include <string>

class analysis_exceptiont;

class analysis_exception_containingt
  : public Catch::MatcherBase<analysis_exceptiont>
{
public:
  explicit analysis_exception_containingt(std::string expected);
  bool match(const analysis_exceptiont &exception) const override;
  std::string describe() const override;

private:
  std::string expected;
};

/// Returns a matcher which matches an analysis_exceptiont, where the
/// `.what()` returns a string containing \p expected.
analysis_exception_containingt
analysis_exception_containing(std::string expected);

#endif // CPROVER_TESTING_UTILS_ANALYSIS_EXCEPTION_H
