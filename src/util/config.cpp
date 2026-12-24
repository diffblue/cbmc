/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "config.h"

#include "arith_tools.h"
#include "cmdline.h"
#include "cprover_prefix.h"
#include "exception_utils.h"
#include "namespace.h"
#include "pointer_expr.h"
#include "simplify_expr.h"
#include "string2int.h"
#include "string_utils.h"
#include "symbol_table_base.h"

#include <climits>
#include <cstdlib>
#include <type_traits>

configt config;

void configt::ansi_ct::set_16()
{
  set_LP32();
}

void configt::ansi_ct::set_32()
{
  set_ILP32();
}

void configt::ansi_ct::set_64()
{
  #ifdef _WIN32
  set_LLP64();
  #else
  set_LP64();
  #endif
}

/// int=32, long=64, pointer=64
void configt::ansi_ct::set_LP64()
{
  bool_width=1*8;
  int_width=4*8;
  long_int_width=8*8;
  char_width=1*8;
  short_int_width=2*8;
  long_long_int_width=8*8;
  pointer_width=8*8;
  single_width=4*8;
  double_width=8*8;
  long_double_width=16*8;
  char_is_unsigned=false;
  wchar_t_is_unsigned=false;
  wchar_t_width=4*8;
  alignment = bytest{1};
  memory_operand_size = bytest{int_width / 8};
}

/// int=64, long=64, pointer=64
// TODO: find the alignment restrictions (per type) of the different
// architectures (currently: sizeof=alignedof)
// TODO: implement the __attribute__((__aligned__(val)))

void configt::ansi_ct::set_ILP64()
{
  bool_width=1*8;
  int_width=8*8;
  long_int_width=8*8;
  char_width=1*8;
  short_int_width=2*8;
  long_long_int_width=8*8;
  pointer_width=8*8;
  single_width=4*8;
  double_width=8*8;
  long_double_width=8*8;
  char_is_unsigned=false;
  wchar_t_is_unsigned=false;
  wchar_t_width=4*8;
  alignment = bytest{1};
  memory_operand_size = bytest{int_width / 8};
}

/// int=32, long=32, pointer=64
void configt::ansi_ct::set_LLP64()
{
  bool_width=1*8;
  int_width=4*8;
  long_int_width=4*8;
  char_width=1*8;
  short_int_width=2*8;
  long_long_int_width=8*8;
  pointer_width=8*8;
  single_width=4*8;
  double_width=8*8;
  long_double_width=8*8;
  char_is_unsigned=false;
  wchar_t_is_unsigned=false;
  wchar_t_width=4*8;
  alignment = bytest{1};
  memory_operand_size = bytest{int_width / 8};
}

/// int=32, long=32, pointer=32
void configt::ansi_ct::set_ILP32()
{
  bool_width=1*8;
  int_width=4*8;
  long_int_width=4*8;
  char_width=1*8;
  short_int_width=2*8;
  long_long_int_width=8*8;
  pointer_width=4*8;
  single_width=4*8;
  double_width=8*8;
  long_double_width=12*8; // really 96 bits on GCC
  char_is_unsigned=false;
  wchar_t_is_unsigned=false;
  wchar_t_width=4*8;
  alignment = bytest{1};
  memory_operand_size = bytest{int_width / 8};
}

/// int=16, long=32, pointer=32
void configt::ansi_ct::set_LP32()
{
  bool_width=1*8;
  int_width=2*8;
  long_int_width=4*8;
  char_width=1*8;
  short_int_width=2*8;
  long_long_int_width=8*8;
  pointer_width=4*8;
  single_width=4*8;
  double_width=8*8;
  long_double_width=8*8;
  char_is_unsigned=false;
  wchar_t_is_unsigned=false;
  wchar_t_width=4*8;
  alignment = bytest{1};
  memory_operand_size = bytest{int_width / 8};
}

/// Sets the architectural parameter recording the order in which compilers
/// evaluate the arguments of a function call from `mode` and
/// `arch_is_x86_family`: Visual Studio evaluates right-to-left on all
/// architectures (verified on x86, x64, arm64), GCC evaluates right-to-left
/// on the x86 family only, and left-to-right is used in all other cases.
/// This needs to be re-invoked when either input changes; in particular,
/// goto-cc switches `mode` after the architecture has been configured.
void configt::ansi_ct::set_argument_evaluation_order()
{
  if(
    mode == flavourt::VISUAL_STUDIO ||
    (arch_is_x86_family && mode == flavourt::GCC))
  {
    argument_evaluation_order = argument_evaluation_ordert::RIGHT_TO_LEFT;
  }
  else
    argument_evaluation_order = argument_evaluation_ordert::LEFT_TO_RIGHT;
}

/// Reports that the Visual Studio flavour, which --os windows selects
/// unless --gcc is given, is not supported for architecture \p arch.
[[noreturn]] static void unsupported_by_visual_studio(const irep_idt &arch)
{
  throw invalid_command_line_argument_exceptiont(
    "architecture " + id2string(arch) +
      " is not supported with the Visual Studio flavour, which --os "
      "windows selects unless --gcc is given",
    "--arch");
}

void configt::ansi_ct::set_arch_spec_i386()
{
  arch_is_x86_family = true;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_ILP32();
  endianness=endiannesst::IS_LITTLE_ENDIAN;
  char_is_unsigned=false;
  NULL_is_zero=true;

  // x86 propagates a NaN operand, quieted, and its default NaN, the QNaN
  // floating-point indefinite, is 0xFFC00000 in single precision (Intel SDM,
  // Vol. 1, 4.8.3.5, 4.8.3.7 and Table 4-3; QEMU, default_nan_pattern
  // 0b11000000 in target/i386/tcg/fpu_helper.c). With two NaN operands, SSE
  // returns the first source operand, signalling or not (Intel SDM, Vol. 1,
  // Table 4-7). A fused multiply-add returns the first NaN of a, b and c,
  // also for 0 * inf + c (Intel SDM, Vol. 1, 14.5.2). QEMU implements the
  // latter, but applies the rule of the x87 FPU to SSE, which a comment
  // there notes to be incorrect. The x87 FPU, which GCC uses for long
  // double, and for float and double on i386 unless -mfpmath=sse is given,
  // returns the NaN with the larger significand, which is not modelled.
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b11000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
  case flavourt::CLANG:
    arch_defines.push_back("i386");
    arch_defines.push_back("__i386");
    arch_defines.push_back("__i386__");
    if(mode == flavourt::CLANG)
      arch_defines.push_back("__LITTLE_ENDIAN__");
    break;

  case flavourt::VISUAL_STUDIO:
    arch_defines.push_back("_M_IX86");
    break;

  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_x86_64()
{
  arch_is_x86_family = true;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_LP64();
  endianness=endiannesst::IS_LITTLE_ENDIAN;
  long_double_width=16*8;
  char_is_unsigned=false;
  NULL_is_zero=true;

  // as on i386
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b11000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
  case flavourt::CLANG:
    arch_defines.push_back("__LP64__");
    arch_defines.push_back("__x86_64");
    arch_defines.push_back("__x86_64__");
    arch_defines.push_back("_LP64");
    arch_defines.push_back("__amd64__");
    arch_defines.push_back("__amd64");

    if(os == ost::OS_MACOS)
      arch_defines.push_back("__LITTLE_ENDIAN__");
    break;

  case flavourt::VISUAL_STUDIO:
    arch_defines.push_back("_M_X64");
    arch_defines.push_back("_M_AMD64");
    break;

  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_power(const irep_idt &subarch)
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  if(subarch=="powerpc")
    set_ILP32();
  else // ppc64 or ppc64le
    set_LP64();

  if(subarch=="ppc64le")
    endianness=endiannesst::IS_LITTLE_ENDIAN;
  else
    endianness=endiannesst::IS_BIG_ENDIAN;

  long_double_width=16*8;
  char_is_unsigned=true;
  NULL_is_zero=true;

  // Propagates, the first NaN operand of a and b, signalling or not; for a
  // fused multiply-add the first NaN of a, c and b; 0 * inf + c returns c;
  // the default NaN is 0x7FC00000 (QEMU, ppc_cpu_reset_hold in
  // target/ppc/cpu_init.c, default_nan_pattern 0b01000000).
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b01000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::ACB;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
  case flavourt::CLANG:
    arch_defines.push_back("__powerpc");
    arch_defines.push_back("__powerpc__");
    arch_defines.push_back("__POWERPC__");
    arch_defines.push_back("__ppc__");

    if(os == ost::OS_MACOS)
      arch_defines.push_back("__BIG_ENDIAN__");

    if(subarch!="powerpc")
    {
      arch_defines.push_back("__powerpc64");
      arch_defines.push_back("__powerpc64__");
      arch_defines.push_back("__PPC64__");
      arch_defines.push_back("__ppc64__");
      if(subarch=="ppc64le")
      {
        arch_defines.push_back("_CALL_ELF=2");
        arch_defines.push_back("__LITTLE_ENDIAN__");
      }
      else
      {
        arch_defines.push_back("_CALL_ELF=1");
        arch_defines.push_back("__BIG_ENDIAN__");
      }
    }
    break;

  case flavourt::VISUAL_STUDIO:
    arch_defines.push_back("_M_PPC");
    break;

  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_arm(const irep_idt &subarch)
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  if(subarch=="arm64")
  {
    set_LP64();
    long_double_width=16*8;
  }
  else
  {
    set_ILP32();
    long_double_width=8*8;
  }

  endianness=endiannesst::IS_LITTLE_ENDIAN;
  char_is_unsigned=true;
  // The procedure call standards for both 32-bit and 64-bit Arm (AAPCS and
  // AAPCS64) make wchar_t an unsigned integer type. Apple, NetBSD, and OpenBSD
  // deviate from this, see configt::set_os_arch_overrides.
  wchar_t_is_unsigned = true;
  NULL_is_zero=true;

  // Propagates unless FPCR.DN (AArch64) or FPSCR.DN (AArch32) is set, which
  // Linux leaves clear, as it leaves FPCR.AH clear. A signalling NaN
  // operand takes precedence, then the first operand, and for a fused
  // multiply-add the addend c, then a and b; 0 * inf + c returns the default
  // NaN if c is quiet; the default NaN is 0x7FC00000 (Arm ARM, FPDefaultNaN,
  // FPProcessNaN, FPProcessNaNs, FPProcessNaNs3, FPMulAdd and FPConvertNaN;
  // QEMU, arm_set_default_fp_behaviours in target/arm/tcg/vfp_helper.c,
  // default_nan_pattern 0b01000000). AArch32 Advanced SIMD instructions,
  // however, always produce the default NaN.
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b01000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::S_AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::S_CAB;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::DEFAULT_NAN_IF_QUIET;

  switch(mode)
  {
  case flavourt::GCC:
  case flavourt::CLANG:
    if(subarch=="arm64")
      arch_defines.push_back("__aarch64__");
    else
      arch_defines.push_back("__arm__");
    if(subarch=="armhf")
      arch_defines.push_back("__ARM_PCS_VFP");
    break;

  case flavourt::VISUAL_STUDIO:
    if(subarch == "arm64")
      arch_defines.push_back("_M_ARM64");
    else
      arch_defines.push_back("_M_ARM");
    break;

  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_alpha()
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_LP64();
  endianness=endiannesst::IS_LITTLE_ENDIAN;
  long_double_width=16*8;
  char_is_unsigned=false;
  NULL_is_zero=true;

  // Propagates, the second NaN operand (Fb) first, signalling or not; the
  // default NaN is 0x7FC00000 (Alpha Architecture Handbook, version 4,
  // 4.7.10.4; QEMU, alpha_cpu_initfn in target/alpha/cpu.c,
  // default_nan_pattern 0b01000000). Alpha has no fused multiply-add
  // instruction; the rule for it is that of computing (a * b) + c with the
  // rule above, which C library implementations do for NaN operands.
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b01000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::BA;
  NaN_3_operand_rule = NaN_3_operand_rulet::CBA;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__alpha__");
    break;

  case flavourt::VISUAL_STUDIO:
    arch_defines.push_back("_M_ALPHA");
    break;

  case flavourt::CLANG:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_mips(const irep_idt &subarch)
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  if(subarch=="mipsel" ||
     subarch=="mips" ||
     subarch=="mipsn32el" ||
     subarch=="mipsn32")
  {
    set_ILP32();
    long_double_width=8*8;
  }
  else
  {
    set_LP64();
    long_double_width=16*8;
  }

  if(subarch=="mipsel" ||
     subarch=="mipsn32el" ||
     subarch=="mips64el")
    endianness=endiannesst::IS_LITTLE_ENDIAN;
  else
    endianness=endiannesst::IS_BIG_ENDIAN;

  char_is_unsigned=false;
  NULL_is_zero=true;

  // These ABIs use the legacy NaN encoding (unlike MIPS R6 or -mnan=2008,
  // which CBMC has no architecture for), in which a NaN is signalling if the
  // most significant fraction bit is set. With it, every NaN result is the
  // default NaN 0x7FBFFFFF (MIPS32 Architecture For Programmers, Vol. I-A,
  // revision 6.01, 6.3.1.5 and Table 6.3; QEMU, restore_snan_bit_mode in
  // target/mips/fpu_helper.h, default_nan_pattern 0b00111111). The operand
  // rules are QEMU's for this mode, which does not use them. The MIPS
  // manual, however, says that a quiet NaN operand is propagated "when
  // possible", as the FPU emulator of Linux (arch/mips/math-emu) does.
  NaN_operand_propagates = false;
  default_NaN_pattern = 0b00111111;
  signalling_NaN_bit_is_one = true;
  NaN_2_operand_rule = NaN_2_operand_rulet::S_AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::S_ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::DEFAULT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__mips__");
    arch_defines.push_back("mips");
    arch_defines.push_back(
      "_MIPS_SZPTR=" + std::to_string(config.ansi_c.pointer_width));
    break;

  case flavourt::VISUAL_STUDIO:
    unsupported_by_visual_studio(subarch);

  case flavourt::CLANG:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_riscv64()
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_LP64();
  endianness = endiannesst::IS_LITTLE_ENDIAN;
  long_double_width = 16 * 8;
  char_is_unsigned = true;
  NULL_is_zero = true;

  // Every NaN result is the canonical NaN 0x7FC00000 (RISC-V unprivileged
  // ISA, F extension, "NaN Generation and Propagation"; QEMU,
  // riscv_cpu_reset_hold in target/riscv/cpu.c, default_nan_pattern
  // 0b01000000); the operand rules are not used.
  NaN_operand_propagates = false;
  default_NaN_pattern = 0b01000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__riscv");
    break;

  case flavourt::VISUAL_STUDIO:
  case flavourt::CLANG:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_s390()
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_ILP32();
  endianness=endiannesst::IS_BIG_ENDIAN;
  long_double_width=16*8;
  char_is_unsigned=true;
  NULL_is_zero=true;

  // Propagates, a signalling NaN operand first, then a, b (and c for a
  // fused multiply-add); 0 * inf + c returns the default NaN, which is
  // 0x7FC00000 (QEMU, s390_cpu_reset_hold in target/s390x/cpu.c,
  // default_nan_pattern 0b01000000).
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b01000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::S_AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::S_ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::DEFAULT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__s390__");
    break;

  case flavourt::VISUAL_STUDIO:
    unsupported_by_visual_studio("s390");

  case flavourt::CLANG:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_s390x()
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_LP64();
  endianness=endiannesst::IS_BIG_ENDIAN;
  char_is_unsigned=true;
  NULL_is_zero=true;

  // as on s390
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b01000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::S_AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::S_ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::DEFAULT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__s390x__");
    break;

  case flavourt::VISUAL_STUDIO:
    unsupported_by_visual_studio("s390x");

  case flavourt::CLANG:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_sparc(const irep_idt &subarch)
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  if(subarch=="sparc64")
  {
    set_LP64();
    long_double_width=16*8;
  }
  else
  {
    set_ILP32();
    long_double_width=16*8;
  }

  endianness=endiannesst::IS_BIG_ENDIAN;
  char_is_unsigned=false;
  NULL_is_zero=true;

  // Propagates, a signalling NaN operand first, then b and a, and for a
  // fused multiply-add c, b and a; 0 * inf + c returns c; the default NaN is
  // 0x7FFFFFFF, with all fraction bits set (QEMU, sparc_cpu_realizefn in
  // target/sparc/cpu.c, default_nan_pattern 0b01111111; Oracle Solaris
  // Studio 12.4, Numerical Computation Guide: quiet_nanf(0) is 0x7FFFFFFF).
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b01111111;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::S_BA;
  NaN_3_operand_rule = NaN_3_operand_rulet::S_CBA;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__sparc__");
    if(subarch=="sparc64")
      arch_defines.push_back("__arch64__");
    break;

  case flavourt::VISUAL_STUDIO:
    unsupported_by_visual_studio(subarch);

  case flavourt::CLANG:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_ia64()
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_LP64();
  long_double_width=16*8;
  endianness=endiannesst::IS_LITTLE_ENDIAN;
  char_is_unsigned=false;
  NULL_is_zero=true;

  // Not verified (QEMU has no such target): the IEEE 754-2019 (6.2.3)
  // recommendation, in the order of the operands, and the default NaN
  // 0x7FC00000.
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b01000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__ia64__");
    arch_defines.push_back("_IA64");
    arch_defines.push_back("__IA64__");
    break;

  case flavourt::VISUAL_STUDIO:
    arch_defines.push_back("_M_IA64");
    break;

  case flavourt::CLANG:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_x32()
{
  arch_is_x86_family = true;
  set_argument_evaluation_order();
  arch_defines.clear();
  // This is a variant of x86_64 that has
  // 32-bit long int and 32-bit pointers.
  set_ILP32();
  long_double_width=16*8; // different from i386
  endianness=endiannesst::IS_LITTLE_ENDIAN;
  char_is_unsigned=false;
  NULL_is_zero=true;

  // as on i386
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b11000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__ILP32__");
    arch_defines.push_back("__x86_64");
    arch_defines.push_back("__x86_64__");
    arch_defines.push_back("__amd64__");
    arch_defines.push_back("__amd64");
    break;

  case flavourt::VISUAL_STUDIO:
    unsupported_by_visual_studio("x32");

  case flavourt::CLANG:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

/// Sets up the widths of variables for the Renesas V850
void configt::ansi_ct::set_arch_spec_v850()
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  // The Renesas V850 is a 32-bit microprocessor used in
  // many automotive applications.  This spec is written from the
  // architecture manual rather than having access to a running
  // system.  Thus some assumptions have been made.

  set_ILP32();

  // Technically, the V850's don't have floating-point at all.
  // However, the RH850, aimed at automotive has both 32-bit and
  // 64-bit IEEE-754 float.
  double_width=8*8;
  long_double_width=8*8;
  endianness=endiannesst::IS_LITTLE_ENDIAN;

  // Without information about the compiler and RTOS, these are guesses
  char_is_unsigned=false;
  NULL_is_zero=true;

  // Not verified (QEMU has no such target): the IEEE 754-2019 (6.2.3)
  // recommendation, in the order of the operands, and the default NaN
  // 0x7FC00000.
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b01000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  // No preprocessor definitions due to lack of information
}

void configt::ansi_ct::set_arch_spec_hppa()
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_ILP32();
  long_double_width=8*8; // different from i386
  endianness=endiannesst::IS_BIG_ENDIAN;
  char_is_unsigned=false;
  NULL_is_zero=true;

  // A NaN is signalling if the most significant fraction bit is set;
  // quieting clears it and sets the second fraction bit; a NaN result
  // propagates a signalling NaN operand first, then a and b; the default NaN
  // has only the second fraction bit set, 0x7FA00000; a conversion to a
  // narrower format sets the second fraction bit if the remaining fraction
  // is zero (PA-RISC 2.0 Architecture, 8-22 and 8-23; QEMU,
  // HELPER(loaded_fr0) in target/hppa/fpu_helper.c, default_nan_pattern
  // 0b00100000, which always sets the second bit when quieting, as the
  // architecture allows). For a fused multiply-add, QEMU uses a, b and c
  // (which a comment there doubts); 0 * inf + c returns c.
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b00100000;
  signalling_NaN_bit_is_one = true;
  NaN_2_operand_rule = NaN_2_operand_rulet::S_AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__hppa__");
    break;

  case flavourt::VISUAL_STUDIO:
    unsupported_by_visual_studio("hppa");

  case flavourt::CLANG:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_sh4()
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_ILP32();
  long_double_width=8*8; // different from i386
  endianness=endiannesst::IS_LITTLE_ENDIAN;
  char_is_unsigned=false;
  NULL_is_zero=true;

  // A NaN is signalling if the most significant fraction bit is set, and
  // every NaN result is the default NaN 0x7FBFFFFF (QEMU,
  // superh_cpu_reset_hold in target/sh4/cpu.c, default_nan_pattern
  // 0b00111111); the operand rules are not used.
  NaN_operand_propagates = false;
  default_NaN_pattern = 0b00111111;
  signalling_NaN_bit_is_one = true;
  NaN_2_operand_rule = NaN_2_operand_rulet::AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__sh__");
    arch_defines.push_back("__SH4__");
    break;

  case flavourt::VISUAL_STUDIO:
    unsupported_by_visual_studio("sh4");

  case flavourt::CLANG:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_loongarch64()
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_LP64();
  endianness = endiannesst::IS_LITTLE_ENDIAN;
  long_double_width = 16 * 8;
  char_is_unsigned = false;
  NULL_is_zero = true;

  // Propagates, a signalling NaN operand first, then a and b, and for a
  // fused multiply-add c, a and b; 0 * inf + c returns c; the default NaN is
  // 0x7FC00000 (QEMU, restore_fp_status in target/loongarch/tcg/fpu_helper.c,
  // default_nan_pattern 0b01000000).
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b01000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::S_AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::S_CAB;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::GCC:
    arch_defines.push_back("__loongarch__");
    break;

  case flavourt::VISUAL_STUDIO:
    unsupported_by_visual_studio("loongarch64");

  case flavourt::CODEWARRIOR:
  case flavourt::CLANG:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

void configt::ansi_ct::set_arch_spec_emscripten()
{
  arch_is_x86_family = false;
  set_argument_evaluation_order();
  arch_defines.clear();
  set_ILP32();
  endianness = endiannesst::IS_LITTLE_ENDIAN;
  long_double_width = 16 * 8;
  char_is_unsigned = false;
  NULL_is_zero = true;

  // WebAssembly makes the sign of a NaN result nondeterministic, as
  // --nan-with-nondet-sign does for other architectures, and its payload:
  // the canonical NaN if all NaN operands are canonical, and any arithmetic
  // NaN otherwise (WebAssembly specification, Numerics, "NaN Propagation";
  // only its deterministic profile always returns the positive canonical
  // NaN). The other members are not used then.
  NaN_sign_is_nondet = true;
  NaN_payload_is_nondet = true;
  NaN_operand_propagates = true;
  default_NaN_pattern = 0b01000000;
  signalling_NaN_bit_is_one = false;
  NaN_2_operand_rule = NaN_2_operand_rulet::AB;
  NaN_3_operand_rule = NaN_3_operand_rulet::ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

  switch(mode)
  {
  case flavourt::CLANG:
    arch_defines.push_back("__EMSCRIPTEN__");
    break;

  case flavourt::VISUAL_STUDIO:
    unsupported_by_visual_studio("emscripten");

  case flavourt::GCC:
  case flavourt::CODEWARRIOR:
  case flavourt::ARM:
  case flavourt::ANSI:
    break;

  case flavourt::NONE:
    UNREACHABLE;
  }
}

configt::ansi_ct::c_standardt configt::ansi_ct::default_c_standard()
{
#if defined(__APPLE__)
  // By default, clang on the Mac builds C code in GNU C11
  return c_standardt::C11;
#elif defined(__FreeBSD__) || defined(__OpenBSD__)
  // By default, clang on FreeBSD builds C code in GNU C99
  // By default, clang on OpenBSD builds C code in C99
  return c_standardt::C99;
#else
  // By default, gcc 5.4 or higher use gnu11; older versions use gnu89
  return c_standardt::C11;
#endif
}

configt::cppt::cpp_standardt configt::cppt::default_cpp_standard()
{
  // g++ 6.3 uses gnu++14
  // g++ 5.4 uses gnu++98
  // clang 6.0 uses c++14
  #if defined _WIN32
  return cpp_standardt::CPP14;
  #else
  return cpp_standardt::CPP98;
  #endif
}

configt::ansi_ct::NaN_operand_precedencet
configt::ansi_ct::NaN_operand_precedence(std::size_t number_of_operands) const
{
  if(number_of_operands == 1)
    return {false, {0}};
  else if(number_of_operands == 2)
  {
    switch(NaN_2_operand_rule)
    {
    case NaN_2_operand_rulet::AB:
      return {false, {0, 1}};
    case NaN_2_operand_rulet::BA:
      return {false, {1, 0}};
    case NaN_2_operand_rulet::S_AB:
      return {true, {0, 1}};
    case NaN_2_operand_rulet::S_BA:
      return {true, {1, 0}};
    }
  }
  else if(number_of_operands == 3)
  {
    switch(NaN_3_operand_rule)
    {
    case NaN_3_operand_rulet::ABC:
      return {false, {0, 1, 2}};
    case NaN_3_operand_rulet::ACB:
      return {false, {0, 2, 1}};
    case NaN_3_operand_rulet::BAC:
      return {false, {1, 0, 2}};
    case NaN_3_operand_rulet::BCA:
      return {false, {1, 2, 0}};
    case NaN_3_operand_rulet::CAB:
      return {false, {2, 0, 1}};
    case NaN_3_operand_rulet::CBA:
      return {false, {2, 1, 0}};
    case NaN_3_operand_rulet::S_ABC:
      return {true, {0, 1, 2}};
    case NaN_3_operand_rulet::S_ACB:
      return {true, {0, 2, 1}};
    case NaN_3_operand_rulet::S_BAC:
      return {true, {1, 0, 2}};
    case NaN_3_operand_rulet::S_BCA:
      return {true, {1, 2, 0}};
    case NaN_3_operand_rulet::S_CAB:
      return {true, {2, 0, 1}};
    case NaN_3_operand_rulet::S_CBA:
      return {true, {2, 1, 0}};
    }
  }

  UNREACHABLE;
}

void configt::ansi_ct::set_translation_time_NaN_rule()
{
  // Compilers evaluate constant expressions with software arithmetic that
  // does not depend on the hardware. For two operands, GCC and Clang return
  // the first NaN operand, quieted, with its sign and payload, and keep the
  // sign and the most significant bits of the payload in conversions. They
  // differ for invalid operations, and in the encoding of NaNs on HPPA,
  // SH-4 and legacy MIPS (signalling_NaN_bit_is_one).
  NaN_sign_is_nondet = false;
  NaN_payload_is_nondet = false;
  NaN_operand_propagates = true;
  NaN_2_operand_rule = NaN_2_operand_rulet::AB;
  // not used: ieee_floatt does not fold fused multiply-adds
  NaN_3_operand_rule = NaN_3_operand_rulet::ABC;
  NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;
  invalid_product_NaN_has_product_sign = false;
  // GCC's NaNs (gcc/real.cc), whose encoding follows the target, so that
  // signalling_NaN_bit_is_one remains that of the architecture: invalid
  // operations give the canonical quiet NaN (get_canonical_qnan), which is
  // 0x7FC00000 in single precision (ieee_single_format), or 0x7FBFFFFF
  // with the encoding of HPPA, SH-4 and legacy MIPS (mips_single_format,
  // whose canonical_nan_lsbs_set gives canonical NaNs all fraction bits but
  // the most significant one in every format), and encode_ieee_single and
  // the like quiet a NaN by changing its most significant fraction bit only
  // (and setting the second one if no other bit is set).
  default_NaN_pattern = signalling_NaN_bit_is_one ? 0b00111111 : 0b01000000;
  quieting_sets_second_NaN_bit = false;
  default_NaN_widens_to_default_NaN = true;

  switch(mode)
  {
  case flavourt::GCC:
    // gcc/fold-const.cc, const_binop: "If either operand is a NaN, just
    // return it". gcc/real.cc: inf - inf is the positive canonical NaN
    // (do_add), 0 * inf, 0 / 0 and inf / inf are the canonical NaN with the
    // sign a->sign ^ b->sign (do_multiply, do_divide), and real_convert keeps
    // the sign. GCC folds invalid operations in initializers only, where it
    // ignores -ftrapping-math (START_FOLD_INIT); elsewhere, they are not
    // constant expressions for GCC.
    invalid_product_NaN_has_product_sign = true;
    break;

  case flavourt::CLANG:
    // clang/lib/AST/ExprConstant.cpp (handleFloatFloatBinOp) uses APFloat.
    // llvm/lib/Support/APFloat.cpp: addOrSubtractSpecials, multiplySpecials
    // and divideSpecials return the first NaN operand, and makeNaN() the
    // positive NaN for invalid operations; convert keeps the sign. APFloat
    // uses the encoding of IEEE 754-2008 for all targets (makeQuiet sets the
    // most significant fraction bit), also for legacy MIPS, whose encoding
    // Clang only applies to __builtin_nan and __builtin_nans
    // (TryEvaluateBuiltinNaN, see builtin_NaN in
    // ansi-c/c_typecheck_expr.cpp). Clang 21.1 for mips-linux-gnu gives
    // 0x7FF8000000000000 for 0.0 / 0.0, and 0x7FFC000000000000 for
    // __builtin_nan("") + 1.0.
    signalling_NaN_bit_is_one = false;
    default_NaN_pattern = 0b01000000;
    break;

  case flavourt::VISUAL_STUDIO:
    // MSVC rejects constant division by zero (error C2124). The UCRT's
    // corecrt_math.h (Windows SDK 10.0.22621.0) defines NAN as
    // -(float)(INFINITY * 0.0F), noting that INFINITY * 0.0F creates a
    // negative NaN, as x86 does at execution time. Not verified: that a NaN
    // operand propagates as with x86 SSE.
    default_NaN_pattern |= 0b10000000;
    break;

  case flavourt::ARM:
  case flavourt::CODEWARRIOR:
  case flavourt::ANSI:
  case flavourt::NONE:
    // Not verified: the recommendation of IEEE 754-2019 (6.2.3) to return
    // a NaN operand, and a positive default NaN, as with Clang, and the
    // encoding of NaNs of GCC.
    break;
  }
}

translation_time_NaN_rulet::translation_time_NaN_rulet()
  : NaN_operand_propagates(config.ansi_c.NaN_operand_propagates),
    default_NaN_pattern(config.ansi_c.default_NaN_pattern),
    signalling_NaN_bit_is_one(config.ansi_c.signalling_NaN_bit_is_one),
    quieting_sets_second_NaN_bit(config.ansi_c.quieting_sets_second_NaN_bit),
    default_NaN_widens_to_default_NaN(
      config.ansi_c.default_NaN_widens_to_default_NaN),
    invalid_product_NaN_has_product_sign(
      config.ansi_c.invalid_product_NaN_has_product_sign),
    NaN_2_operand_rule(config.ansi_c.NaN_2_operand_rule),
    NaN_3_operand_rule(config.ansi_c.NaN_3_operand_rule),
    NaN_inf_zero_rule(config.ansi_c.NaN_inf_zero_rule),
    NaN_sign_is_nondet(config.ansi_c.NaN_sign_is_nondet),
    NaN_payload_is_nondet(config.ansi_c.NaN_payload_is_nondet)
{
  config.ansi_c.set_translation_time_NaN_rule();
}

translation_time_NaN_rulet::~translation_time_NaN_rulet()
{
  config.ansi_c.NaN_operand_propagates = NaN_operand_propagates;
  config.ansi_c.default_NaN_pattern = default_NaN_pattern;
  config.ansi_c.signalling_NaN_bit_is_one = signalling_NaN_bit_is_one;
  config.ansi_c.quieting_sets_second_NaN_bit = quieting_sets_second_NaN_bit;
  config.ansi_c.default_NaN_widens_to_default_NaN =
    default_NaN_widens_to_default_NaN;
  config.ansi_c.invalid_product_NaN_has_product_sign =
    invalid_product_NaN_has_product_sign;
  config.ansi_c.NaN_2_operand_rule = NaN_2_operand_rule;
  config.ansi_c.NaN_3_operand_rule = NaN_3_operand_rule;
  config.ansi_c.NaN_inf_zero_rule = NaN_inf_zero_rule;
  config.ansi_c.NaN_sign_is_nondet = NaN_sign_is_nondet;
  config.ansi_c.NaN_payload_is_nondet = NaN_payload_is_nondet;
}

void configt::set_arch(const irep_idt &arch)
{
  ansi_c.arch=arch;
  ansi_c.arch_defines.clear();
  // the architecture may set these as well
  ansi_c.NaN_sign_is_nondet = ansi_c.NaN_sign_is_nondet_requested;
  ansi_c.NaN_payload_is_nondet = false;
  // the rules of all architectures, which GCC's evaluations during
  // translation differ from (see set_translation_time_NaN_rule)
  ansi_c.invalid_product_NaN_has_product_sign = false;
  ansi_c.quieting_sets_second_NaN_bit = true;
  ansi_c.default_NaN_widens_to_default_NaN = false;

  if(arch=="none")
  {
    // the architecture for people who can't commit
    ansi_c.endianness=configt::ansi_ct::endiannesst::NO_ENDIANNESS;
    ansi_c.lib=configt::ansi_ct::libt::LIB_NONE;
    ansi_c.NULL_is_zero=false;
    ansi_c.arch_is_x86_family = false;
    ansi_c.set_argument_evaluation_order();
    // the IEEE 754-2019 (6.2.3) recommendation, in the order of the
    // operands, and the IEEE 754-2008 (6.2.1) quiet bit
    ansi_c.NaN_operand_propagates = true;
    ansi_c.default_NaN_pattern = 0b01000000;
    ansi_c.signalling_NaN_bit_is_one = false;
    ansi_c.NaN_2_operand_rule = ansi_ct::NaN_2_operand_rulet::AB;
    ansi_c.NaN_3_operand_rule = ansi_ct::NaN_3_operand_rulet::ABC;
    ansi_c.NaN_inf_zero_rule = ansi_ct::NaN_inf_zero_rulet::INPUT_NAN;

    if(sizeof(long int)==8)
      ansi_c.set_64();
    else
      ansi_c.set_32();
  }
  else if(arch=="alpha")
    ansi_c.set_arch_spec_alpha();
  else if(arch=="arm64" ||
          arch=="armel" ||
          arch=="armhf" ||
          arch=="arm")
    ansi_c.set_arch_spec_arm(arch);
  else if(arch=="mips64el" ||
          arch=="mipsn32el" ||
          arch=="mipsel" ||
          arch=="mips64" ||
          arch=="mipsn32" ||
          arch=="mips")
    ansi_c.set_arch_spec_mips(arch);
  else if(arch=="powerpc" ||
          arch=="ppc64" ||
          arch=="ppc64le")
    ansi_c.set_arch_spec_power(arch);
  else if(arch == "riscv64")
    ansi_c.set_arch_spec_riscv64();
  else if(arch=="sparc" ||
          arch=="sparc64")
    ansi_c.set_arch_spec_sparc(arch);
  else if(arch=="ia64")
    ansi_c.set_arch_spec_ia64();
  else if(arch=="s390x")
    ansi_c.set_arch_spec_s390x();
  else if(arch=="s390")
    ansi_c.set_arch_spec_s390();
  else if(arch=="x32")
    ansi_c.set_arch_spec_x32();
  else if(arch=="v850")
    ansi_c.set_arch_spec_v850();
  else if(arch=="hppa")
    ansi_c.set_arch_spec_hppa();
  else if(arch=="sh4")
    ansi_c.set_arch_spec_sh4();
  else if(arch=="x86_64")
    ansi_c.set_arch_spec_x86_64();
  else if(arch=="i386")
    ansi_c.set_arch_spec_i386();
  else if(arch == "loongarch64")
    ansi_c.set_arch_spec_loongarch64();
  else if(arch == "emscripten")
    ansi_c.set_arch_spec_emscripten();
  else
  {
    // We run on something new and unknown.
    // We verify for i386 instead.
    ansi_c.set_arch_spec_i386();
    ansi_c.arch="i386";
  }
}

/// \brief Parses the `object_bits` argument from the command line arguments.
/// \param argument The command line argument to parse the `object_bits` from.
/// \param pointer_width The width of a pointer in bits. This is used to check
///   the value of object_bits is within the valid range.
/// \return A `bv_encodingt` on successful parsing. In the case where an invalid
///    argument is specified, an `invalid_command_line_argument_exceptiont` will
///    be thrown.
configt::bv_encodingt parse_object_bits_encoding(
  const std::string &argument,
  const std::size_t pointer_width)
{
  const auto throw_for_reason = [&](const std::string &reason) {
    throw invalid_command_line_argument_exceptiont(
      "Value of \"" + argument + "\" given for object-bits is " + reason +
        ". object-bits must be positive and less than the pointer width (" +
        std::to_string(pointer_width) + ") ",
      "--object_bits");
  };
  const auto object_bits = string2optional<unsigned int>(argument);
  if(!object_bits)
    throw_for_reason("not a valid unsigned integer");
  if(*object_bits == 0 || *object_bits >= pointer_width)
    throw_for_reason("out of range");

  configt::bv_encodingt bv_encoding;
  bv_encoding.object_bits = *object_bits;
  bv_encoding.is_object_bits_default = false;
  return bv_encoding;
}

void configt::set_os_arch_overrides()
{
  const irep_idt &os = ansi_c.os_name;
  const irep_idt &arch = ansi_c.arch;
  const bool is_arm =
    arch == "arm64" || arch == "armhf" || arch == "armel" || arch == "arm";

  if(os == "windows")
  {
    // 64-bit Windows uses the LLP64 data model, whatever the
    // architecture: sizeof(void *)==8, but sizeof(long)==4!
    if(ansi_c.pointer_width == 64)
      ansi_c.set_LLP64();

    // On Windows, char is signed (Visual Studio's /J makes it
    // unsigned), and wchar_t is unsigned 16 bit, regardless of the
    // compiler used.
    ansi_c.char_is_unsigned = false;
    ansi_c.wchar_t_width = 2 * 8;
    ansi_c.wchar_t_is_unsigned = true;

    // long double is the same as double in Visual Studio,
    // but it's 16 bytes with GCC with the 64-bit target.
    if(arch == "x86_64" && ansi_c.mode == ansi_ct::flavourt::GCC)
      ansi_c.long_double_width = 16 * 8;
    else
      ansi_c.long_double_width = 8 * 8;
  }
  else if(os == "macos" && is_arm)
  {
    // Apple's Arm platforms deviate from AAPCS/AAPCS64, see
    // https://developer.apple.com/documentation/xcode/
    // writing_arm64_code_for_apple_platforms#//apple_ref/doc/uid/TP40013702-SW1
    ansi_c.char_is_unsigned = false;
    ansi_c.wchar_t_is_unsigned = false;
    ansi_c.long_double_width = 8 * 8;
  }
  else if((os == "netbsd" || os == "openbsd") && is_arm)
  {
    // NetBSD and OpenBSD deviate from AAPCS/AAPCS64: wchar_t is int.
    ansi_c.wchar_t_is_unsigned = false;
  }
  else if(
    os == "freebsd" &&
    (arch == "powerpc" || arch == "ppc64" || arch == "ppc64le"))
  {
    // FreeBSD/PowerPC does not use the 128-bit long double assumed by
    // set_arch_spec_power(): it is 64-bit, except on powerpc64le since
    // FreeBSD 16.0, where it is IEEE binary128.  The width is a property
    // of the release, which the target triple does not carry, so follow
    // the toolchain when verifying natively and assume FreeBSD >= 16.0
    // when cross-verifying.
    if(arch == this_architecture() && os == this_operating_system())
      ansi_c.long_double_width = sizeof(long double) * CHAR_BIT;
    else if(arch == "ppc64le")
      ansi_c.long_double_width = 16 * 8;
    else
      ansi_c.long_double_width = 8 * 8;
  }
}

bool configt::set(const cmdlinet &cmdline)
{
  // defaults -- we match the architecture we have ourselves

  cpp.cpp_standard=cppt::default_cpp_standard();

  ansi_c.single_precision_constant=false;
  ansi_c.allow_anonymous_struct_embedding = false;
  ansi_c.for_has_scope=true; // C99 or later
  ansi_c.ts_18661_3_Floatn_types=false;
  ansi_c.__float128_is_keyword = false;
  ansi_c.float16_type = false;
  ansi_c.bf16_type = false;
  ansi_c.fp16_type = false;
  ansi_c.c_standard=ansi_ct::default_c_standard();
  ansi_c.endianness=ansi_ct::endiannesst::NO_ENDIANNESS;
  ansi_c.os=ansi_ct::ost::NO_OS;
  ansi_c.arch="none";
  ansi_c.lib=configt::ansi_ct::libt::LIB_NONE;
  // NOLINTNEXTLINE(readability/casting)
  ansi_c.NULL_is_zero=reinterpret_cast<size_t>(nullptr)==0;

  // Default is ROUND_TO_EVEN, justified by C99:
  // 1 At program startup the floating-point environment is initialized as
  // prescribed by IEC 60559:
  // - All floating-point exception status flags are cleared.
  // - The rounding direction mode is rounding to nearest.
  ansi_c.rounding_mode=ieee_floatt::ROUND_TO_EVEN;

  // set_arch sets ansi_c.NaN_sign_is_nondet from this
  ansi_c.NaN_sign_is_nondet_requested = cmdline.isset("nan-with-nondet-sign");

  if(cmdline.isset("function"))
    main=cmdline.get_value("function");

  if(cmdline.isset('D'))
    ansi_c.defines=cmdline.get_values('D');

  if(cmdline.isset('I'))
    ansi_c.include_paths=cmdline.get_values('I');

  if(cmdline.isset("classpath"))
  {
    // Specifying -classpath or -cp overrides any setting of the
    // CLASSPATH environment variable.
    set_classpath(cmdline.get_value("classpath"));
  }
  else if(cmdline.isset("cp"))
  {
    // Specifying -classpath or -cp overrides any setting of the
    // CLASSPATH environment variable.
    set_classpath(cmdline.get_value("cp"));
  }
  else
  {
    // environment variable set?
    const char *CLASSPATH=getenv("CLASSPATH");
    if(CLASSPATH!=nullptr)
      set_classpath(CLASSPATH);
    else
      set_classpath("."); // default
  }

  if(cmdline.isset("main-class"))
    java.main_class=cmdline.get_value("main-class");

  if(cmdline.isset("include"))
    ansi_c.include_files=cmdline.get_values("include");

  // the default architecture is the one we run on
  irep_idt this_arch=this_architecture();
  irep_idt arch=this_arch;

  // let's pick an OS now
  // the default is the one we run on
  irep_idt this_os=this_operating_system();
  irep_idt os=this_os;

  if(cmdline.isset("i386-linux"))
  {
    os="linux";
    arch="i386";
  }
  else if(cmdline.isset("i386-win32") ||
          cmdline.isset("win32"))
  {
    os="windows";
    arch="i386";
  }
  else if(cmdline.isset("winx64"))
  {
    os="windows";
    arch="x86_64";
  }
  else if(cmdline.isset("i386-macos"))
  {
    os="macos";
    arch="i386";
  }
  else if(cmdline.isset("ppc-macos"))
  {
    arch="powerpc";
    os="macos";
  }

  if(cmdline.isset("arch"))
  {
    arch=cmdline.get_value("arch");
  }

  if(cmdline.isset("os"))
  {
    os=cmdline.get_value("os");
  }

  if(os=="windows")
  {
    // Cygwin uses GCC throughout, use i386-linux
    // MinGW needs --win32 --gcc
    ansi_c.lib=configt::ansi_ct::libt::LIB_FULL;
    ansi_c.os=configt::ansi_ct::ost::OS_WIN;

    if(cmdline.isset("gcc"))
    {
      // There are gcc versions that target Windows (MinGW for example),
      // and we support that.
      ansi_c.preprocessor=ansi_ct::preprocessort::GCC;
      ansi_c.mode=ansi_ct::flavourt::GCC;

      // enable Cygwin
      #ifdef _WIN32
      ansi_c.defines.push_back("__CYGWIN__");
      #endif

      // MinGW has extra defines
      ansi_c.defines.push_back("__int64=long long");
    }
    else
    {
      // On Windows, our default is Visual Studio.
      // On FreeBSD, it's clang.
      // On anything else, it's GCC as the preprocessor,
      // but we recognize the Visual Studio language,
      // which is somewhat inconsistent.
      #ifdef _WIN32
      ansi_c.preprocessor=ansi_ct::preprocessort::VISUAL_STUDIO;
      ansi_c.mode=ansi_ct::flavourt::VISUAL_STUDIO;
#elif defined(__FreeBSD__) || defined(__OpenBSD__)
      ansi_c.preprocessor=ansi_ct::preprocessort::CLANG;
      ansi_c.mode=ansi_ct::flavourt::VISUAL_STUDIO;
#else
      ansi_c.preprocessor=ansi_ct::preprocessort::GCC;
      ansi_c.mode=ansi_ct::flavourt::VISUAL_STUDIO;
#endif

      cpp.cpp_standard = cppt::cpp_standardt::CPP14;
    }
  }
  else if(os=="macos")
  {
    ansi_c.lib=configt::ansi_ct::libt::LIB_FULL;
    ansi_c.os=configt::ansi_ct::ost::OS_MACOS;
    ansi_c.mode = ansi_ct::flavourt::CLANG;
    ansi_c.preprocessor=ansi_ct::preprocessort::CLANG;
    // configure_gcc sets these with additional version-of-clang level of
    // detail, but the below are reasonable defaults for modern clang
    // installations
    ansi_c.__float128_is_keyword = true;
    ansi_c.float16_type = true;
    ansi_c.bf16_type = true;
    ansi_c.fp16_type = true;
  }
  else if(os == "linux" || os == "solaris" || os == "netbsd" || os == "hurd")
  {
    ansi_c.lib=configt::ansi_ct::libt::LIB_FULL;
    ansi_c.os=configt::ansi_ct::ost::OS_LINUX;
    ansi_c.mode=ansi_ct::flavourt::GCC;
    ansi_c.preprocessor=ansi_ct::preprocessort::GCC;
  }
  else if(os == "freebsd" || os == "openbsd")
  {
    ansi_c.lib=configt::ansi_ct::libt::LIB_FULL;
    ansi_c.os=configt::ansi_ct::ost::OS_LINUX;
    ansi_c.mode=ansi_ct::flavourt::CLANG;
    ansi_c.preprocessor=ansi_ct::preprocessort::CLANG;
    // configure_gcc sets these with additional version-of-clang level of
    // detail, but the below are reasonable defaults for modern clang
    // installations
    ansi_c.__float128_is_keyword = true;
    ansi_c.float16_type = true;
    ansi_c.bf16_type = true;
    ansi_c.fp16_type = true;
  }
  else
  {
    // give up, but use reasonable defaults
    ansi_c.lib=configt::ansi_ct::libt::LIB_FULL;
    ansi_c.os=configt::ansi_ct::ost::OS_LINUX;
    ansi_c.mode=ansi_ct::flavourt::GCC;
    ansi_c.preprocessor=ansi_ct::preprocessort::GCC;
  }

  if(ansi_c.preprocessor == ansi_ct::preprocessort::GCC)
    ansi_c.gcc__float128_type = true;

  ansi_c.os_name = os;
  set_arch(arch);
  set_os_arch_overrides();

  // Let's check some of the type widths in case we run
  // the same architecture and OS that we are verifying for.
  if(arch==this_arch && os==this_os)
  {
    INVARIANT(
      ansi_c.int_width == sizeof(int) * CHAR_BIT,
      "int width shall be equal to the system int width");
    INVARIANT(
      ansi_c.long_int_width == sizeof(long) * CHAR_BIT,
      "long int width shall be equal to the system long int width");
    INVARIANT(
      ansi_c.bool_width == sizeof(bool) * CHAR_BIT,
      "bool width shall be equal to the system bool width");
    INVARIANT(
      ansi_c.char_width == sizeof(char) * CHAR_BIT,
      "char width shall be equal to the system char width");
    INVARIANT(
      ansi_c.short_int_width == sizeof(short) * CHAR_BIT,
      "short int width shall be equal to the system short int width");
    INVARIANT(
      ansi_c.long_long_int_width == sizeof(long long) * CHAR_BIT,
      "long long int width shall be equal to the system long long int width");
    INVARIANT(
      ansi_c.pointer_width == sizeof(void *) * CHAR_BIT,
      "pointer width shall be equal to the system pointer width");
    INVARIANT(
      ansi_c.single_width == sizeof(float) * CHAR_BIT,
      "float width shall be equal to the system float width");
    INVARIANT(
      ansi_c.double_width == sizeof(double) * CHAR_BIT,
      "double width shall be equal to the system double width");
    INVARIANT(
      ansi_c.char_is_unsigned ==
        (static_cast<char>((1 << CHAR_BIT) - 1) == (1 << CHAR_BIT) - 1),
      "char_is_unsigned flag shall indicate system char unsignedness");
    INVARIANT(
      ansi_c.wchar_t_width == sizeof(wchar_t) * CHAR_BIT,
      "wchar_t width shall be equal to the system wchar_t width");
    INVARIANT(
      ansi_c.wchar_t_is_unsigned == std::is_unsigned<wchar_t>::value,
      "wchar_t_is_unsigned flag shall indicate system wchar_t unsignedness");

#ifndef _WIN32
    // On Windows, long double width varies by compiler
    INVARIANT(
      ansi_c.long_double_width == sizeof(long double) * CHAR_BIT,
      "long double width shall be equal to the system long double width");
#endif
  }

  // the following allows overriding the defaults
  const auto set_data_model = [&]()
  {
    if(cmdline.isset("16"))
      ansi_c.set_16();

    if(cmdline.isset("32"))
      ansi_c.set_32();

    if(cmdline.isset("64"))
      ansi_c.set_64();

    if(cmdline.isset("LP64"))
      ansi_c.set_LP64(); // int=32, long=64, pointer=64

    if(cmdline.isset("ILP64"))
      ansi_c.set_ILP64(); // int=64, long=64, pointer=64

    if(cmdline.isset("LLP64"))
      ansi_c.set_LLP64(); // int=32, long=32, pointer=64

    if(cmdline.isset("ILP32"))
      ansi_c.set_ILP32(); // int=32, long=32, pointer=32

    if(cmdline.isset("LP32"))
      ansi_c.set_LP32(); // int=16, long=32, pointer=32
  };
  set_data_model();

  // On x86, the preprocessor gets -m32 or -m64 according to the pointer
  // width (see c_preprocess.cpp), which selects i386 or x86_64. Select the
  // same architecture here, so that its predefined macros and properties
  // agree with the preprocessor's, then apply the data model again.
  if(
    (arch == "x86_64" && ansi_c.pointer_width == 32) ||
    ((arch == "i386" || arch == "x32") && ansi_c.pointer_width == 64))
  {
    arch = ansi_c.pointer_width == 32 ? "i386" : "x86_64";
    set_arch(arch);
    set_os_arch_overrides();
    set_data_model();
  }

  if(cmdline.isset("string-abstraction"))
    ansi_c.string_abstraction=true;
  else
    ansi_c.string_abstraction=false;

  if(cmdline.isset("dfcc-debug-lib"))
    ansi_c.dfcc_debug_lib = true;
  else
    ansi_c.dfcc_debug_lib = false;

  if(cmdline.isset("dfcc-simple-invalid-pointer-model"))
    ansi_c.simple_invalid_pointer_model = true;
  else
    ansi_c.simple_invalid_pointer_model = false;

  if(cmdline.isset("no-library"))
    ansi_c.lib=configt::ansi_ct::libt::LIB_NONE;

  if(cmdline.isset("little-endian"))
    ansi_c.endianness=configt::ansi_ct::endiannesst::IS_LITTLE_ENDIAN;

  if(cmdline.isset("big-endian"))
    ansi_c.endianness=configt::ansi_ct::endiannesst::IS_BIG_ENDIAN;

  if(cmdline.isset("little-endian") &&
     cmdline.isset("big-endian"))
    return true;

  if(cmdline.isset("unsigned-char"))
    ansi_c.char_is_unsigned=true;

  if(cmdline.isset("round-to-even") ||
     cmdline.isset("round-to-nearest"))
    ansi_c.rounding_mode=ieee_floatt::ROUND_TO_EVEN;

  if(cmdline.isset("round-to-plus-inf"))
    ansi_c.rounding_mode=ieee_floatt::ROUND_TO_PLUS_INF;

  if(cmdline.isset("round-to-minus-inf"))
    ansi_c.rounding_mode=ieee_floatt::ROUND_TO_MINUS_INF;

  if(cmdline.isset("round-to-zero"))
    ansi_c.rounding_mode=ieee_floatt::ROUND_TO_ZERO;

  if(cmdline.isset("object-bits"))
  {
    bv_encoding = parse_object_bits_encoding(
      cmdline.get_value("object-bits"), ansi_c.pointer_width);
  }

  if(cmdline.isset("malloc-fail-assert") && cmdline.isset("malloc-fail-null"))
  {
    throw invalid_command_line_argument_exceptiont{
      "at most one malloc failure mode is acceptable", "--malloc-fail-null"};
  }
  if(cmdline.isset("malloc-fail-null"))
    ansi_c.malloc_failure_mode = ansi_c.malloc_failure_mode_return_null;
  if(cmdline.isset("malloc-fail-assert"))
    ansi_c.malloc_failure_mode = ansi_c.malloc_failure_mode_assert_then_assume;

  if(cmdline.isset("malloc-may-fail"))
  {
    ansi_c.malloc_may_fail = true;
  }
  if(cmdline.isset("no-malloc-may-fail"))
  {
    ansi_c.malloc_may_fail = false;
    ansi_c.malloc_failure_mode = ansi_ct::malloc_failure_mode_none;
  }

  if(cmdline.isset("c89"))
    ansi_c.set_c89();

  if(cmdline.isset("c99"))
    ansi_c.set_c99();

  if(cmdline.isset("c11"))
    ansi_c.set_c11();

  if(cmdline.isset("c17"))
    ansi_c.set_c17();

  if(cmdline.isset("c23"))
    ansi_c.set_c23();

  if(cmdline.isset("cpp98"))
    cpp.set_cpp98();

  if(cmdline.isset("cpp03"))
    cpp.set_cpp03();

  if(cmdline.isset("cpp11"))
    cpp.set_cpp11();

  if(cmdline.isset("cpp14"))
    cpp.set_cpp14();

  if(cmdline.isset("cpp17"))
    cpp.set_cpp17();

  if(cmdline.isset("cpp20"))
    cpp.set_cpp20();

  if(cmdline.isset("cpp23"))
    cpp.set_cpp23();

  // set the upper bound for argc
  if(os == "windows")
  {
    // On Windows, CreateProcess accepts no more than 32767 characters, so make
    // that a hard limit.
    ansi_c.max_argc = mp_integer{32767};
  }
  else
  {
    // For other systems assume argc is no larger than the what would make argv
    // the largest representable array (when using signed integers to represent
    // array sizes):
    // 2^(pointer_width - 1) / (pointer_width / char_width) is the maximum
    // number of argv elements sysconf(ARG_MAX) is likely much lower than this,
    // but we don't know that value for the verification target platform.
    const auto pointer_bits_2log =
      address_bits(ansi_c.pointer_width / ansi_c.char_width);
    if(ansi_c.pointer_width - pointer_bits_2log - 1 <= ansi_c.int_width)
    {
      ansi_c.max_argc =
        power(2, config.ansi_c.int_width - pointer_bits_2log - 1);
    }
    // otherwise we leave argc unconstrained
  }

  return false;
}

std::string configt::ansi_ct::os_to_string(ost os)
{
  // clang-format off
  switch(os)
  {
  case ost::OS_LINUX: return "linux";
  case ost::OS_MACOS: return "macos";
  case ost::OS_WIN: return "win";
  case ost::NO_OS: return "none";
  }
  // clang-format on

  UNREACHABLE;
}

configt::ansi_ct::ost configt::ansi_ct::string_to_os(const std::string &os)
{
  if(os=="linux")
    return ost::OS_LINUX;
  else if(os=="macos")
    return ost::OS_MACOS;
  else if(os=="win")
    return ost::OS_WIN;
  else
    return ost::NO_OS;
}

static irep_idt string_from_ns(
  const namespacet &ns,
  const std::string &what)
{
  const irep_idt id=CPROVER_PREFIX "architecture_"+what;
  const symbolt *symbol;

  const bool not_found = ns.lookup(id, symbol);
  INVARIANT(!not_found, id2string(id) + " must be in namespace");

  const exprt &tmp=symbol->value;

  INVARIANT(
    tmp.id() == ID_address_of &&
      to_address_of_expr(tmp).object().id() == ID_index &&
      to_index_expr(to_address_of_expr(tmp).object()).array().id() ==
        ID_string_constant,
    "symbol table configuration entry '" + id2string(id) +
      "' must be a string constant");

  return to_index_expr(to_address_of_expr(tmp).object()).array().get(ID_value);
}

static unsigned unsigned_from_ns(
  const namespacet &ns,
  const std::string &what)
{
  const irep_idt id=CPROVER_PREFIX "architecture_"+what;
  const symbolt *symbol;

  const bool not_found = ns.lookup(id, symbol);
  INVARIANT(!not_found, id2string(id) + " must be in namespace");

  exprt tmp=symbol->value;
  simplify(tmp, ns);

  INVARIANT(
    tmp.is_constant(),
    "symbol table configuration entry '" + id2string(id) +
      "' must be a constant");

  mp_integer int_value;

  const bool error = to_integer(to_constant_expr(tmp), int_value);
  INVARIANT(
    !error,
    "symbol table configuration entry '" + id2string(id) +
      "' must be convertible to mp_integer");

  return numeric_cast_v<unsigned>(int_value);
}

void configt::set_from_symbol_table(const symbol_table_baset &symbol_table)
{
  // maybe not compiled from C/C++
  if(symbol_table.symbols.find(CPROVER_PREFIX "architecture_" "int_width")==
     symbol_table.symbols.end())
    return;

  namespacet ns(symbol_table);

  // clear defines
  ansi_c.defines.clear();

  // first set architecture to get some defaults
  if(symbol_table.symbols.find(CPROVER_PREFIX "architecture_" "arch")==
     symbol_table.symbols.end())
    set_arch(id2string(this_architecture()));
  else
    set_arch(string_from_ns(ns, "arch"));

  ansi_c.int_width=unsigned_from_ns(ns, "int_width");
  ansi_c.long_int_width=unsigned_from_ns(ns, "long_int_width");
  ansi_c.bool_width=1*8;
  ansi_c.char_width=unsigned_from_ns(ns, "char_width");
  ansi_c.short_int_width=unsigned_from_ns(ns, "short_int_width");
  ansi_c.long_long_int_width=unsigned_from_ns(ns, "long_long_int_width");
  ansi_c.pointer_width=unsigned_from_ns(ns, "pointer_width");
  ansi_c.single_width=unsigned_from_ns(ns, "single_width");
  ansi_c.double_width=unsigned_from_ns(ns, "double_width");
  ansi_c.long_double_width=unsigned_from_ns(ns, "long_double_width");
  ansi_c.wchar_t_width=unsigned_from_ns(ns, "wchar_t_width");

  ansi_c.char_is_unsigned=unsigned_from_ns(ns, "char_is_unsigned")!=0;
  ansi_c.wchar_t_is_unsigned=unsigned_from_ns(ns, "wchar_t_is_unsigned")!=0;
  // for_has_scope, single_precision_constant, rounding_mode,
  // ts_18661_3_Floatn_types, __float128_is_keyword, float16_type, bf16_type,
  // fp16_type are not architectural features, and thus not stored in namespace

  ansi_c.alignment = bytest{unsigned_from_ns(ns, "alignment")};

  ansi_c.memory_operand_size =
    bytest{unsigned_from_ns(ns, "memory_operand_size")};

  ansi_c.endianness=(ansi_ct::endiannesst)unsigned_from_ns(ns, "endianness");

  if(symbol_table.symbols.find(CPROVER_PREFIX "architecture_" "os")==
     symbol_table.symbols.end())
    ansi_c.os=ansi_ct::string_to_os(id2string(this_operating_system()));
  else
    ansi_c.os=ansi_ct::string_to_os(id2string(string_from_ns(ns, "os")));

  ansi_c.NULL_is_zero = unsigned_from_ns(ns, "NULL_is_zero") != 0;

  // goto binaries created before this architecture parameter was introduced
  // may lack the symbol; keep the default set via set_arch above in that
  // case. Note that this fallback depends on the loading tool's compiler
  // flavour (`mode` is not stored in goto binaries), so, e.g., an old
  // Clang-produced x86-family binary loaded with GCC defaults is modelled
  // as right-to-left.
  if(
    symbol_table.symbols.find(CPROVER_PREFIX "architecture_"
                                             "argument_evaluation_order") !=
    symbol_table.symbols.end())
  {
    ansi_c.argument_evaluation_order =
      static_cast<ansi_ct::argument_evaluation_ordert>(
        unsigned_from_ns(ns, "argument_evaluation_order"));
  }

  // mode, preprocessor (and all preprocessor command line options),
  // lib, string_abstraction not stored in namespace

  set_object_bits_from_symbol_table(symbol_table);
}

/// Sets the number of bits used for object addresses
/// \param symbol_table: The symbol table
void configt::set_object_bits_from_symbol_table(
  const symbol_table_baset &symbol_table)
{
  // has been overridden by command line option,
  //   thus do not apply language defaults
  if(!bv_encoding.is_object_bits_default)
    return;

  // set object_bits according to entry point language
  if(const auto maybe_symbol=symbol_table.lookup(CPROVER_PREFIX "_start"))
  {
    const symbolt &entry_point_symbol=*maybe_symbol;

    if(entry_point_symbol.mode==ID_java)
      bv_encoding.object_bits=java.default_object_bits;
    else if(entry_point_symbol.mode==ID_C)
      bv_encoding.object_bits=ansi_c.default_object_bits;
    else if(entry_point_symbol.mode==ID_cpp)
      bv_encoding.object_bits=cpp.default_object_bits;
    DATA_INVARIANT(
      0<bv_encoding.object_bits && bv_encoding.object_bits<ansi_c.pointer_width,
      "object_bits should fit into pointer width");
  }
}

std::string configt::object_bits_info()
{
  return "Running with "+std::to_string(bv_encoding.object_bits)+
    " object bits, "+
    std::to_string(ansi_c.pointer_width-bv_encoding.object_bits)+
    " offset bits ("+
    (bv_encoding.is_object_bits_default ? "default" : "user-specified")+
    ")";
}

// clang-format off
irep_idt configt::this_architecture()
{
  irep_idt this_arch;

  // following http://wiki.debian.org/ArchitectureSpecificsMemo

  #ifdef __alpha__
  this_arch = "alpha";
  #elif defined(__armel__)
  this_arch = "armel";
  #elif defined(__aarch64__)
  this_arch = "arm64";
  #elif defined(__arm__)
    #ifdef __ARM_PCS_VFP
    this_arch = "armhf"; // variant of arm with hard float
    #else
    this_arch = "arm";
    #endif
  #elif defined(_MIPSEL)
    #if _MIPS_SIM==_ABIO32
    this_arch = "mipsel";
    #elif _MIPS_SIM==_ABIN32
    this_arch = "mipsn32el";
    #else
    this_arch = "mips64el";
    #endif
  #elif defined(__mips__)
    #if _MIPS_SIM==_ABIO32
    this_arch = "mips";
    #elif _MIPS_SIM==_ABIN32
    this_arch = "mipsn32";
    #else
    this_arch = "mips64";
    #endif
  #elif defined(__powerpc__)
    #if defined(__ppc64__) || defined(__PPC64__) || \
        defined(__powerpc64__) || defined(__POWERPC64__)
      #ifdef __LITTLE_ENDIAN__
      this_arch = "ppc64le";
      #else
      this_arch = "ppc64";
      #endif
    #else
    this_arch = "powerpc";
    #endif
  #elif defined(__riscv)
    this_arch = "riscv64";
  #elif defined(__sparc__)
    #ifdef __arch64__
      this_arch = "sparc64";
    #else
      this_arch = "sparc";
    #endif
  #elif defined(__ia64__)
    this_arch = "ia64";
  #elif defined(__s390x__)
    this_arch = "s390x";
  #elif defined(__s390__)
    this_arch = "s390";
  #elif defined(__x86_64__)
    #ifdef __ILP32__
      this_arch = "x32"; // variant of x86_64 with 32-bit pointers
    #else
      this_arch = "x86_64";
    #endif
  #elif defined(__i386__)
    this_arch = "i386";
  #elif defined(_WIN64)
    this_arch = "x86_64";
  #elif defined(_WIN32)
    this_arch = "i386";
  #elif defined(__hppa__)
    this_arch = "hppa";
  #elif defined(__sh__)
    this_arch = "sh4";
  #elif defined(__loongarch__)
    this_arch = "loongarch64";
  #elif defined(__EMSCRIPTEN__)
    this_arch = "emscripten";
  #else
    // something new and unknown!
    this_arch = "unknown";
  #endif

  return this_arch;
}
// clang-format on

void configt::set_classpath(const std::string &cp)
{
// These are separated by colons on Unix, and semicolons on
// Windows.
#ifdef _WIN32
  const char cp_separator = ';';
#else
  const char cp_separator = ':';
#endif

  std::vector<std::string> class_path =
    split_string(cp, cp_separator);
  java.classpath.insert(
    java.classpath.end(), class_path.begin(), class_path.end());
}

irep_idt configt::this_operating_system()
{
  irep_idt this_os;

  #ifdef _WIN32
  this_os="windows";
  #elif __APPLE__
  this_os="macos";
  #elif __FreeBSD__
  this_os="freebsd";
#elif __OpenBSD__
  this_os = "openbsd";
#elif __NetBSD__
  this_os = "netbsd";
#elif __linux__
  this_os="linux";
#elif __SVR4
  this_os="solaris";
#elif __gnu_hurd__
  this_os = "hurd";
#elif __EMSCRIPTEN__
  this_os = "emscripten";
#else
  this_os="unknown";
#endif

  return this_os;
}

/// The maximum allocation size is determined by the number of bits that
/// are left in the pointer of width `ansi_c.pointer_width`.
///
/// The allocation size cannot exceed the number represented by the (signed)
/// offset, otherwise it would not be possible to store a pointer into a
/// valid bit of memory. Therefore, the max allocation size is
/// 2^(offset_bits - 1), where the offset bits is the number of bits left in the
/// pointer after the object bits.
///
/// The offset must be signed, as a pointer can point to the end of the memory
/// block, and needs to be able to point back to the start.
/// \return The size in bytes of the maximum allocation supported.
mp_integer configt::max_malloc_size() const
{
  PRECONDITION(ansi_c.pointer_width >= 1);
  PRECONDITION(bv_encoding.object_bits < ansi_c.pointer_width);
  PRECONDITION(bv_encoding.object_bits >= 1);
  const auto offset_bits = ansi_c.pointer_width - bv_encoding.object_bits;
  // We require the offset to be able to express upto allocation_size - 1,
  // but also down to -allocation_size, therefore the size is allowable
  // is number of bits, less the signed bit.
  const auto bits_for_positive_offset = offset_bits - 1;
  return ((mp_integer)1) << (mp_integer)bits_for_positive_offset;
}

irep_idt configt::rounding_mode_identifier()
{
  return CPROVER_PREFIX "rounding_mode";
}
