/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "cprover_library.h"

#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/symbol_table_base.h>

#include "ansi_c_language.h"

#include <sstream>

static std::string get_cprover_library_text(
  const std::set<irep_idt> &functions,
  const symbol_table_baset &symbol_table,
  const bool force_load)
{
  std::ostringstream library_text;

  library_text << "#line 1 \"<built-in-additions>\"\n"
                  "#define " CPROVER_PREFIX "malloc_failure_mode "
               << std::to_string(config.ansi_c.malloc_failure_mode)
               << "\n"
                  "#define " CPROVER_PREFIX "malloc_failure_mode_return_null "
               << std::to_string(config.ansi_c.malloc_failure_mode_return_null)
               << "\n"
                  "#define " CPROVER_PREFIX
                  "malloc_failure_mode_assert_then_assume "
               << std::to_string(
                    config.ansi_c.malloc_failure_mode_assert_then_assume)
               << "\n"
                  "#define " CPROVER_PREFIX "malloc_may_fail "
               << std::to_string(config.ansi_c.malloc_may_fail) << "\n";

  library_text <<
    "#line 1 \"<builtin-library>\"\n"
    "#undef inline\n";

  if(config.ansi_c.string_abstraction)
    library_text << "#define " CPROVER_PREFIX "STRING_ABSTRACTION\n";

  if(config.ansi_c.dfcc_debug_lib)
    library_text << "#define " CPROVER_PREFIX "DFCC_DEBUG_LIB\n";

  if(config.ansi_c.simple_invalid_pointer_model)
    library_text << "#define " CPROVER_PREFIX
                    "DFCC_SIMPLE_INVALID_POINTER_MODEL\n";

  // GCC's encoding of quiet and signalling NaNs, for the models of nan,
  // __builtin_nan and __builtin_nans
  if(config.ansi_c.signalling_NaN_bit_is_one)
    library_text << "#define " CPROVER_PREFIX "SIGNALLING_NAN_BIT_IS_ONE\n";

  // glibc's issignaling, and the glibc functions that use it, take a NaN
  // whose most significant fraction bit is set to be signalling on HPPA and
  // legacy MIPS (HIGH_ORDER_BIT_IS_SET_FOR_SNAN in sysdeps/hppa and
  // sysdeps/mips, nan-high-order-bit.h), but not on SH-4, which uses the
  // generic definition, unlike GCC and the hardware
  if(config.ansi_c.signalling_NaN_bit_is_one && config.ansi_c.arch != "sh4")
  {
    library_text << "#define " CPROVER_PREFIX
                    "GLIBC_SIGNALLING_NAN_BIT_IS_ONE\n";
  }

  // glibc's fmax, fmaxf, fmin and fminf for RISC-V return the canonical NaN,
  // which is the default NaN there, for two NaN arguments
  // (sysdeps/riscv/rvd/s_fmax.c and sysdeps/riscv/rvf/s_fmaxf.c)
  if(config.ansi_c.arch == "riscv64")
    library_text << "#define " CPROVER_PREFIX
                    "GLIBC_FMAX_NANS_GIVE_DEFAULT_NAN\n";

  // glibc's pow, as GCC compiles it for AArch64, computes the NaN result for
  // two NaN arguments x and y as y + x rather than x + y, as the source says
  // (sysdeps/ieee754/dbl-64/e_pow.c), which matters when neither or both of
  // them are signalling
  if(config.ansi_c.arch == "arm64")
    library_text << "#define " CPROVER_PREFIX "GLIBC_POW_NAN_IS_Y_PLUS_X\n";

  // cprover_library.inc may not have been generated when running Doxygen, thus
  // make Doxygen skip this part
  /// \cond
  const struct cprover_library_entryt cprover_library[] =
#include "cprover_library.inc" // IWYU pragma: keep
    ;                          // NOLINT(whitespace/semicolon)
  /// \endcond

  return get_cprover_library_text(
    functions, symbol_table, cprover_library, library_text.str(), force_load);
}

std::string get_cprover_library_text(
  const std::set<irep_idt> &functions,
  const symbol_table_baset &symbol_table,
  const struct cprover_library_entryt cprover_library[],
  const std::string &prologue,
  const bool force_load)
{
  // the default mode is ios_base::out which means subsequent write to the
  // stream will overwrite the original content
  std::ostringstream library_text(prologue, std::ios_base::ate);

  std::size_t count=0;

  for(const cprover_library_entryt *e = cprover_library; e->function != nullptr;
      e++)
  {
    irep_idt id=e->function;

    if(functions.find(id)!=functions.end())
    {
      symbol_table_baset::symbolst::const_iterator old =
        symbol_table.symbols.find(id);

      if(
        force_load ||
        (old != symbol_table.symbols.end() && old->second.value.is_nil()))
      {
        count++;
        library_text << e->model << '\n';
      }
    }
  }

  if(count==0)
    return std::string();
  else
    return library_text.str();
}

void cprover_c_library_factory(
  const std::set<irep_idt> &functions,
  const symbol_table_baset &symbol_table,
  symbol_table_baset &dest_symbol_table,
  message_handlert &message_handler)
{
  if(config.ansi_c.lib==configt::ansi_ct::libt::LIB_NONE)
    return;

  std::string library_text =
    get_cprover_library_text(functions, symbol_table, false);

  add_library(library_text, dest_symbol_table, message_handler);
}

void add_library(
  const std::string &src,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler,
  const std::set<irep_idt> &keep)
{
  if(src.empty())
    return;

  std::istringstream in(src);

  ansi_c_languaget ansi_c_language;
  ansi_c_language.parse(in, "", message_handler);

  ansi_c_language.typecheck(
    symbol_table, "<built-in-library>", message_handler, true, keep);
}

void cprover_c_library_factory_force_load(
  const std::set<irep_idt> &functions,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler)
{
  std::string library_text =
    get_cprover_library_text(functions, symbol_table, true);
  add_library(library_text, symbol_table, message_handler, functions);
}
