/// Author: Diffblue Ltd.

#include "analysis_exception.h"

#include <util/exception_utils.h>

#include <utility>

analysis_exception_containingt
analysis_exception_containing(std::string expected)
{
  return analysis_exception_containingt{std::move(expected)};
}

analysis_exception_containingt::analysis_exception_containingt(
  std::string expected)
  : expected{std::move(expected)}
{
}

bool analysis_exception_containingt::match(
  const analysis_exceptiont &exception) const
{
  const std::string what = exception.what();
  return what.find(expected) != std::string::npos;
}

std::string analysis_exception_containingt::describe() const
{
  return std::string{"analysis_exceptiont with `.what' containing - \""} +
         expected + "\"";
}
