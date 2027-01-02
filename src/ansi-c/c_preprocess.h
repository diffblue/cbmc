/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_ANSI_C_C_PREPROCESS_H
#define CPROVER_ANSI_C_C_PREPROCESS_H

#include <util/config.h>

#include <iosfwd>
#include <string>
#include <vector>

class message_handlert;

bool c_preprocess(
  const std::string &path,
  std::ostream &outstream,
  message_handlert &message_handler);

bool c_preprocess(
  std::istream &instream,
  std::ostream &outstream,
  message_handlert &message_handler);

// returns 'true' in case of error
bool test_c_preprocessor(message_handlert &message_handler);

/// The `-D` and `-U` options that make the macros which gcc or clang
/// predefine describe CBMC's target (`config.ansi_c`). CBMC preprocesses
/// with the host's gcc or clang also for another target, e.g., for
/// `--arch s390x` on x86_64, and these predefine macros for the
/// architecture they were built for. The options, in this order:
/// - `-D` for each of `config.ansi_c.arch_defines`.
/// - `_LP64` and `__LP64__`: defined iff the data model is LP64.
/// - Unless the target has no byte order (`--arch none`), in which case the
///   preprocessor's macros are kept, the macros for the byte order:
///   - `__BYTE_ORDER__`: with gcc and clang.
///   - `__FLOAT_WORD_ORDER__`: with gcc only, as clang does not define it.
///   - `__BIG_ENDIAN__` or `__LITTLE_ENDIAN__`, for the target's byte
///     order: with clang always, with gcc only where `arch_defines` has
///     one of them, e.g., for powerpc. The other one is undefined, and so
///     are both with gcc for other architectures, e.g., the
///     `__LITTLE_ENDIAN__` that gcc for ppc64le predefines, for x86_64.
///
/// The last two items follow the first as `arch_defines` does not change
/// with the data model options (e.g., `--LLP64` keeps x86_64's `_LP64`)
/// nor with `--big-endian` and `--little-endian` (e.g., ppc64's
/// `__BIG_ENDIAN__`). The user's `-D` options are to follow these options,
/// so that they can override them.
/// \param preprocessor: gcc or clang
/// \return the options, in the order in which to pass them
std::vector<std::string>
gcc_clang_target_macro_options(configt::ansi_ct::preprocessort preprocessor);

#endif // CPROVER_ANSI_C_C_PREPROCESS_H
