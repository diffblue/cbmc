// N5008 [over.match.best] + [over.ics.user] + [temp.deduct] +
// [class.conv.ctor]: overload resolution of `std::filesystem::remove(name)`
// (name : std::string) selects `remove(const path&)` by forming the
// user-defined conversion std::string -> std::filesystem::path through path's
// converting constructor.  A conversion's viability depends only on the source
// and destination types, not on the scope of the call site.
//
// The call is written inside an OUT-OF-LINE, qualified member definition
// (`wrapper::cleanup`, defined after <filesystem> is included).  The
// converting constructor of std::filesystem::path must be found while
// type-checking this deferred body just as for the identical call in a free
// function at namespace scope (a constructor is named after its class).
//
// Reduced from src/util/tempfile.cpp (`temporary_filet::~temporary_filet`)
// keeping the real <string>/<filesystem> includes.
//
// The property under test is a *front-end* one -- that the out-of-line body is
// accepted -- so `cleanup()` is intentionally not called from main (its heavy
// std::filesystem/locale machinery need not be symbolically executed); the mere
// fact that the translation unit type-checks exercises the conversion.

#include <string>

extern "C" void __CPROVER_assert(int, const char *);

struct wrapper
{
  std::string name;
  int cleanup();
};

#include <filesystem>

int wrapper::cleanup()
{
  std::filesystem::remove(name);
  return 42;
}

int main()
{
  // Reached only if the out-of-line wrapper::cleanup() above type-checked
  // (otherwise the whole translation unit fails with CONVERSION ERROR).
  __CPROVER_assert(
    sizeof(wrapper) > 0, "front-end accepted the out-of-line body");
  // Non-vacuity guard: a deliberately wrong property that must FAIL.
  __CPROVER_assert(sizeof(wrapper) == 0, "WRONG: must fail");
  return 0;
}
