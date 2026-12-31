/*******************************************************************\

Module: Create hybrid binary with goto-binary section

Author: Daniel Kroening

Date: May 2018

\*******************************************************************/

/// \file
/// Create hybrid binary with goto-binary section

#ifndef CPROVER_GOTO_CC_HYBRID_BINARY_H
#define CPROVER_GOTO_CC_HYBRID_BINARY_H

#include <string>

class message_handlert;

/// The goto binary that goto-cc wrote to an output file, moved aside so that
/// the native compiler, assembler or linker can write the same file, into
/// which \ref hybrid_binary then merges the goto binary. The destructor
/// removes the moved goto binary, so that it also does not remain when the
/// native tool or the merge fails, or when an exception propagates.
class saved_goto_binaryt
{
public:
  /// Renames \p output_file to \p output_file + \p suffix.
  /// \param output_file: the goto binary that goto-cc wrote
  /// \param suffix: the suffix of the name of the moved goto binary
  /// \throw std::filesystem::filesystem_error if renaming fails
  saved_goto_binaryt(const std::string &output_file, const std::string &suffix);

  saved_goto_binaryt(const saved_goto_binaryt &) = delete;
  saved_goto_binaryt &operator=(const saved_goto_binaryt &) = delete;

  /// Removes the moved goto binary, if it still exists, ignoring errors.
  ~saved_goto_binaryt();

  /// \return the file that the native tool is to write
  const std::string &output_file() const
  {
    return output;
  }

  /// \return the file that holds the goto binary
  const std::string &goto_binary_file() const
  {
    return goto_binary;
  }

private:
  std::string output;
  std::string goto_binary;
};

/// \brief Merges a goto binary into an object file (e.g. ELF)
/// \param compiler_or_linker: The name of the gcc or ld executable, used to
///   deduce the name of objcopy
/// \param goto_binary_file: The file name of the goto binary, which the
///   caller removes (see \ref saved_goto_binaryt)
/// \param output_file: The name of the object file; the result is stored here.
/// \param building_executable: The \p output_file is an executable.
/// \param message_handler: Message handler for output.
/// \param linking_efi: Set to true if linking x86 EFI binaries to relax error
///   checking.
int hybrid_binary(
  const std::string &compiler_or_linker,
  const std::string &goto_binary_file,
  const std::string &output_file,
  bool building_executable,
  message_handlert &message_handler,
  bool linking_efi = false);

/// Return the name of the objcopy tool matching the chosen compiler or linker
/// command.
/// \param compiler_or_linker: Compiler or linker commmand
std::string objcopy_command(const std::string &compiler_or_linker);

#endif // CPROVER_GOTO_CC_HYBRID_BINARY_H
