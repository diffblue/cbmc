/*******************************************************************\

Module:

Author: Daniel Kroening

\*******************************************************************/


#ifndef CPROVER_UTIL_TEMPFILE_H
#define CPROVER_UTIL_TEMPFILE_H

#include <string>

// Returns an unused file name for a writeable temporary file,
// and makes sure it exists.
std::string get_temporary_file(
  const std::string &prefix,
  const std::string &suffix);

// The below deletes the temporary file upon destruction,
// cleaning up after you in case of exceptions.
// Except on Windows, the handler of SIGTERM that install_signal_catcher
// installs (see signal_catcher.h) deletes the file as well.
class temporary_filet
{
public:
  /// Create a new temporary file, see \ref get_temporary_file.
  /// \param prefix: start of the base name of the file
  /// \param suffix: end of the name of the file
  temporary_filet(const std::string &prefix, const std::string &suffix);

  // Using the copy constructor would delete the file twice.
  temporary_filet(const temporary_filet &)=delete;

  temporary_filet(temporary_filet &&other)
  {
    name.swap(other.name);
  }

  // get the name
  std::string operator()() const
  {
    return name;
  }

  // will delete the file
  ~temporary_filet();

protected:
  std::string name;
};

#endif // CPROVER_UTIL_TEMPFILE_H
