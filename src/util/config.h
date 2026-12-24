/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_UTIL_CONFIG_H
#define CPROVER_UTIL_CONFIG_H

#include "ieee_float.h"
#include "irep.h"
#include "mp_arith.h"

#include <cstdint>
#include <list>
#include <optional>
#include <vector>

class cmdlinet;
class symbol_table_baset;

// Configt is the one place beyond *_parse_options where options are ... parsed.
// Options that are handled by configt are documented here.

#define OPT_CONFIG_C_CPP                                                       \
  "D:I:(include):(function)"                                                   \
  "(c89)(c99)(c11)(c17)(c23)(cpp98)(cpp03)(cpp11)(cpp14)(cpp17)(cpp20)(cpp23)" \
  "(unsigned-char)"                                                            \
  "(round-to-even)(round-to-nearest)"                                          \
  "(round-to-plus-inf)(round-to-minus-inf)(round-to-zero)"                     \
  "(nan-with-nondet-sign)"                                                     \
  "(no-library)"

#define HELP_CONFIG_C_CPP                                                      \
  " {y-I} {upath} \t set include path (C/C++)\n"                               \
  " {y--include} {ufile} \t set include file (C/C++)\n"                        \
  " {y-D} {umacro} \t define preprocessor macro (C/C++)\n"                     \
  " {y--c89}, {y--c99}, {y--c11},\n {y--c17}, {y--c23} \t "                    \
  "set C language standard (default: " +                                       \
    std::string(                                                               \
      configt::ansi_ct::default_c_standard() ==                                \
          configt::ansi_ct::c_standardt::C89                                   \
        ? "c89"                                                                \
      : configt::ansi_ct::default_c_standard() ==                              \
          configt::ansi_ct::c_standardt::C99                                   \
        ? "c99"                                                                \
      : configt::ansi_ct::default_c_standard() ==                              \
          configt::ansi_ct::c_standardt::C11                                   \
        ? "c11"                                                                \
      : configt::ansi_ct::default_c_standard() ==                              \
          configt::ansi_ct::c_standardt::C17                                   \
        ? "c17"                                                                \
      : configt::ansi_ct::default_c_standard() ==                              \
          configt::ansi_ct::c_standardt::C23                                   \
        ? "c23"                                                                \
        : "") +                                                                \
    ")\n"                                                                      \
    " {y--cpp98}, {y--cpp03}, {y--cpp11},\n {y--cpp14}, {y--cpp17},\n"         \
    " {y--cpp20}, {y--cpp23} \t "                                              \
    "set C++ language standard (default: " +                                   \
    std::string(                                                               \
      configt::cppt::default_cpp_standard() ==                                 \
          configt::cppt::cpp_standardt::CPP98                                  \
        ? "cpp98"                                                              \
      : configt::cppt::default_cpp_standard() ==                               \
          configt::cppt::cpp_standardt::CPP03                                  \
        ? "cpp03"                                                              \
      : configt::cppt::default_cpp_standard() ==                               \
          configt::cppt::cpp_standardt::CPP11                                  \
        ? "cpp11"                                                              \
      : configt::cppt::default_cpp_standard() ==                               \
          configt::cppt::cpp_standardt::CPP14                                  \
        ? "cpp14"                                                              \
      : configt::cppt::default_cpp_standard() ==                               \
          configt::cppt::cpp_standardt::CPP17                                  \
        ? "cpp17"                                                              \
      : configt::cppt::default_cpp_standard() ==                               \
          configt::cppt::cpp_standardt::CPP20                                  \
        ? "cpp20"                                                              \
      : configt::cppt::default_cpp_standard() ==                               \
          configt::cppt::cpp_standardt::CPP23                                  \
        ? "cpp23"                                                              \
        : "") +                                                                \
    ")\n"                                                                      \
    " {y--unsigned-char} \t make \"char\" unsigned by default\n"               \
    " {y--round-to-nearest}, {y--round-to-even} \t "                           \
    "rounding towards nearest even (default)\n"                                \
    " {y--round-to-plus-inf} \t rounding towards plus infinity\n"              \
    " {y--round-to-minus-inf} \t rounding towards minus infinity\n"            \
    " {y--round-to-zero} \t rounding towards zero\n"                           \
    " {y--nan-with-nondet-sign} \t make the sign of NaN results of "           \
    "arithmetic operations and conversions at execution time "                 \
    "nondeterministic (default: as on the architecture)\n"                     \
    " {y--no-library} \t disable built-in abstract C library\n"

#define OPT_CONFIG_LIBRARY                                                     \
  "(malloc-fail-assert)(malloc-fail-null)(malloc-may-fail)"                    \
  "(no-malloc-may-fail)"                                                       \
  "(string-abstraction)"                                                       \
  "(dfcc-debug-lib)"                                                           \
  "(dfcc-simple-invalid-pointer-model)"

#define HELP_CONFIG_LIBRARY                                                    \
  " {y--malloc-may-fail} \t allow malloc calls to return a null pointer\n"     \
  " {y--no-malloc-may-fail} \t disable potential malloc failure\n"             \
  " {y--malloc-fail-assert} \t "                                               \
  "set malloc failure mode to assert-then-assume\n"                            \
  " {y--malloc-fail-null} \t set malloc failure mode to return null\n"         \
  " {y--string-abstraction} \t track C string lengths and zero-termination\n"  \
  " {y--dfcc-debug-lib} \t enable debug assertions in the cprover contracts "  \
  "library\n"                                                                  \
  " {y--dfcc-simple-invalid-pointer-model} \t use simplified invalid pointer " \
  "model in the cprover contracts library (faster, unsound)\n"

#define OPT_CONFIG_JAVA "(classpath)(cp)(main-class)"

#define OPT_CONFIG_PLATFORM                                                    \
  "(arch):(os):"                                                               \
  "(16)(32)(64)(LP64)(ILP64)(LLP64)(ILP32)(LP32)"                              \
  "(little-endian)(big-endian)"                                                \
  "(i386-linux)"                                                               \
  "(i386-win32)(win32)(winx64)"                                                \
  "(i386-macos)(ppc-macos)"                                                    \
  "(gcc)"

#define HELP_CONFIG_PLATFORM                                                   \
  " {y--arch} {uarch_name} \t "                                                \
  "set architecture (default: " +                                              \
    id2string(configt::this_architecture()) +                                  \
    ") to one of: {yalpha}, {yarm}, {yarm64}, {yarmel}, {yarmhf}, "            \
    "{yemscripten}, {yhppa}, {yi386}, {yia64}, {yloongarch64}, {ymips}, "      \
    "{ymips64}, {ymips64el}, {ymipsel}, {ymipsn32}, "                          \
    "{ymipsn32el}, {ypowerpc}, {yppc64}, {yppc64le}, {yriscv64}, {ys390}, "    \
    "{ys390x}, {ysh4}, {ysparc}, {ysparc64}, {yv850}, {yx32}, {yx86_64}, or "  \
    "{ynone}\n"                                                                \
    " {y--os} {uos_name} \t "                                                  \
    "set operating system (default: " +                                        \
    id2string(configt::this_operating_system()) +                              \
    ") to one of: {yfreebsd}, {ylinux}, {ymacos}, {ynetbsd}, {yopenbsd}, "     \
    "{ysolaris}, {yhurd}, or {ywindows}\n"                                     \
    " {y--i386-linux}, {y--i386-win32}, {y--i386-macos}, {y--ppc-macos}, "     \
    "{y--win32}, {y--winx64} \t "                                              \
    "set architecture and operating system\n"                                  \
    " {y--LP64}, {y--ILP64}, {y--LLP64}, {y--ILP32}, {y--LP32} \t "            \
    "set width of int, long and pointers, but don't override default "         \
    "architecture and operating system, except that a change of pointer "      \
    "width selects {yi386} or {yx86_64} on {yi386}, {yx32} and {yx86_64}\n"    \
    " {y--16}, {y--32}, {y--64} \t "                                           \
    "equivalent to {y--LP32}, {y--ILP32}, {y--LP64} (on Windows: "             \
    "{y--LLP64})\n"                                                            \
    " {y--little-endian} \t allow little-endian word-byte conversions\n"       \
    " {y--big-endian} \t allow big-endian word-byte conversions\n"             \
    " {y--gcc} \t use GCC as preprocessor\n"

#define OPT_CONFIG_BACKEND "(object-bits):"

#define HELP_CONFIG_BACKEND                                                    \
  " {y--object-bits} {un} \t number of bits used for object addresses\n"

/*! \brief Globally accessible architectural configuration
*/
class configt
{
public:
  struct ansi_ct
  {
    // for ANSI-C, measured in bits (using bitst would add some type safety)
    std::size_t int_width;
    std::size_t long_int_width;
    std::size_t bool_width;
    std::size_t char_width;
    std::size_t short_int_width;
    std::size_t long_long_int_width;
    std::size_t pointer_width;
    std::size_t single_width;
    std::size_t double_width;
    std::size_t long_double_width;
    std::size_t wchar_t_width;

    // various language options
    bool char_is_unsigned, wchar_t_is_unsigned;
    bool for_has_scope;
    bool ts_18661_3_Floatn_types; // ISO/IEC TS 18661-3:2015
    bool gcc__float128_type;      // __float128, a gcc extension since 4.3/4.5
    bool __float128_is_keyword;   // __float128 as a keyword (and not typedef)
    bool float16_type;            // _Float16 (Clang >= 15, GCC >= 12)
    bool bf16_type;               // __bf16 (Clang >= 15, GCC >= 13)
    bool fp16_type;               // __fp16 (GCC >= 4.5 on ARM, Clang >= 6)
    bool single_precision_constant;
    bool allow_anonymous_struct_embedding; // -fms-extensions (partial)
    enum class c_standardt
    {
      C89,
      C99,
      C11,
      C17,
      C23
    } c_standard;
    static c_standardt default_c_standard();

    void set_c89()
    {
      c_standard = c_standardt::C89;
      for_has_scope = false;
    }
    void set_c99()
    {
      c_standard = c_standardt::C99;
      for_has_scope = true;
    }
    void set_c11()
    {
      c_standard = c_standardt::C11;
      for_has_scope = true;
    }
    void set_c17()
    {
      c_standard = c_standardt::C17;
      for_has_scope = true;
    }
    void set_c23()
    {
      c_standard = c_standardt::C23;
      for_has_scope = true;
    }

    ieee_floatt::rounding_modet rounding_mode;

    // The sign and the payload of a NaN result of an arithmetic operation or
    // conversion, which IEEE 754-2019 (6.2.3, 6.3) leaves unspecified. The
    // bit operations negate, abs and copysign are not affected: they set the
    // sign bit of a NaN as of any other value, and keep the payload. The
    // set_arch_spec_* functions set the members below as on the
    // architecture, following the per-target settings of QEMU's softfloat
    // (float_status, see include/fpu/softfloat-types.h in QEMU).

    /// Whether a NaN result of an operation with a NaN operand is that
    /// operand, quieted if it is signalling, with its sign and payload, as
    /// IEEE 754-2019 (6.2.3) recommends; a conversion keeps the most
    /// significant bits of the payload. When several operands are NaNs,
    /// \ref NaN_2_operand_rule, \ref NaN_3_operand_rule and
    /// \ref NaN_inf_zero_rule choose the operand. If false (QEMU's
    /// default_nan_mode), and when no operand is a NaN (an invalid operation,
    /// such as 0/0), the result is the default NaN, with the sign of a
    /// product if \ref invalid_product_NaN_has_product_sign holds.
    bool NaN_operand_propagates = true;

    /// The encoding of the default NaN, as QEMU's default_nan_pattern
    /// (set_float_default_nan_pattern): bit 7 is the sign, bits 6 to 0 are
    /// the most significant bits of the fraction, and bit 0 is replicated
    /// into the remaining fraction bits. For example, 0b01000000 gives
    /// 0x7FC00000 in single precision, and 0b01111111 gives 0x7FFFFFFF.
    std::uint8_t default_NaN_pattern = 0b01000000;

    /// Whether a NaN is signalling if the most significant bit of its
    /// fraction is set, and quiet if it is clear (QEMU's
    /// float_snan_bit_is_one; HPPA, SH-4 and the legacy NaN encoding of
    /// MIPS), rather than the other way round, as IEEE 754-2008 (6.2.1)
    /// recommends. Quieting a signalling NaN then clears this bit and sets
    /// the next one (QEMU's parts_silence_nan_frac), see
    /// \ref quieting_sets_second_NaN_bit.
    bool signalling_NaN_bit_is_one = false;

    /// With \ref signalling_NaN_bit_is_one, whether quieting a signalling
    /// NaN, which clears the most significant fraction bit, always sets the
    /// second most significant one, as QEMU does for HPPA
    /// (parts_silence_nan_frac), rather than only if no other fraction bit
    /// is set, so that the result is a NaN rather than an infinity, as GCC
    /// does when it evaluates constant expressions (encode_ieee_single and
    /// the like in gcc/real.cc, see \ref set_translation_time_NaN_rule).
    /// Without signalling_NaN_bit_is_one, quieting sets the most significant
    /// fraction bit, and this member does not apply.
    bool quieting_sets_second_NaN_bit = true;

    /// Whether the conversion of a NaN whose fraction, once quieted, is that
    /// of the default NaN (see \ref default_NaN_pattern) to a format with
    /// more fraction bits gives the fraction of the default NaN of that
    /// format, rather than appending zeros. GCC does this when it evaluates
    /// constant expressions (see \ref set_translation_time_NaN_rule): it
    /// marks its default NaN as canonical (get_canonical_qnan in
    /// gcc/real.cc), keeps the mark in conversions (real_convert), and
    /// encodes canonical NaNs with all fraction bits but the most significant
    /// one set in the formats of HPPA, SH-4 and legacy MIPS
    /// (canonical_nan_lsbs_set of mips_single_format and the like). The
    /// encoding does not show the mark, so that a NaN that GCC does not mark,
    /// but which has the same bits, such as __builtin_nanf("0x3fffff") there,
    /// converts to the default NaN as well. This makes no difference for
    /// default NaNs whose least significant fraction bit is clear.
    bool default_NaN_widens_to_default_NaN = false;

    /// Whether the NaN result of an invalid multiplication or division
    /// without NaN operands (0 * inf, 0 / 0, inf / inf), the default NaN, has
    /// the sign that a product or quotient of numbers with the signs of the
    /// operands has, their exclusive or, rather than the sign of the default
    /// NaN. No architecture does this, but GCC does when it evaluates
    /// constant expressions (see \ref set_translation_time_NaN_rule).
    bool invalid_product_NaN_has_product_sign = false;

    /// Which NaN operand of an operation with two operands a and b (in the
    /// order of the operands of the expression) a NaN result propagates,
    /// mirroring QEMU's Float2NaNPropRule. With the S_ variants, a
    /// signalling NaN operand (see \ref signalling_NaN_bit_is_one) takes
    /// precedence over a quiet one.
    enum class NaN_2_operand_rulet
    {
      AB,   ///< a, then b (float_2nan_prop_ab)
      BA,   ///< b, then a (float_2nan_prop_ba)
      S_AB, ///< a signalling NaN, then a, then b (float_2nan_prop_s_ab)
      S_BA  ///< a signalling NaN, then b, then a (float_2nan_prop_s_ba)
    };
    NaN_2_operand_rulet NaN_2_operand_rule = NaN_2_operand_rulet::AB;

    /// The same as \ref NaN_2_operand_rulet for the operands a, b and c of a
    /// fused multiply-add a * b + c, mirroring QEMU's Float3NaNPropRule: for
    /// example, S_CAB prefers a signalling NaN, and then c, a and b in this
    /// order (float_3nan_prop_s_cab).
    enum class NaN_3_operand_rulet
    {
      ABC,
      ACB,
      BAC,
      BCA,
      CAB,
      CBA,
      S_ABC,
      S_ACB,
      S_BAC,
      S_BCA,
      S_CAB,
      S_CBA
    };
    NaN_3_operand_rulet NaN_3_operand_rule = NaN_3_operand_rulet::ABC;

    /// The NaN result of a fused multiply-add 0 * inf + c or inf * 0 + c
    /// with a NaN c, mirroring QEMU's FloatInfZeroNaNRule.
    enum class NaN_inf_zero_rulet
    {
      /// c, as \ref NaN_3_operand_rule chooses (float_infzeronan_dnan_never)
      INPUT_NAN,
      /// the default NaN (float_infzeronan_dnan_always)
      DEFAULT_NAN,
      /// the default NaN if c is quiet, and c if it is signalling
      /// (float_infzeronan_dnan_if_qnan)
      DEFAULT_NAN_IF_QUIET
    };
    NaN_inf_zero_rulet NaN_inf_zero_rule = NaN_inf_zero_rulet::INPUT_NAN;

    /// The order in which the NaN operands of an operation are considered
    /// for a NaN result, see \ref NaN_operand_precedence.
    struct NaN_operand_precedencet
    {
      /// whether a signalling NaN operand takes precedence over quiet ones
      bool signalling_first;
      /// the indices of the operands, the one that takes precedence first
      std::vector<std::size_t> order;
    };

    /// \param number_of_operands: the number of floating-point operands of
    ///   the operation: 1, 2, or 3 for a fused multiply-add
    /// \return the order in which a NaN result propagates a NaN operand, as
    ///   \ref NaN_2_operand_rule or \ref NaN_3_operand_rule specify; the
    ///   solver encodings and constant folding (ieee_floatt) implement it
    NaN_operand_precedencet
    NaN_operand_precedence(std::size_t number_of_operands) const;

    /// Whether the sign of every NaN result of an arithmetic operation or
    /// conversion is nondeterministic, which holds for any IEEE 754
    /// platform, and also covers compilers that swap the operands of
    /// commutative operations. This takes precedence over the members above
    /// for the sign, but not for the payload.
    /// configt::set_arch sets it if --nan-with-nondet-sign is given (see
    /// \ref NaN_sign_is_nondet_requested), or if the architecture
    /// (WebAssembly) makes the sign nondeterministic.
    bool NaN_sign_is_nondet = false;

    /// Whether --nan-with-nondet-sign is given.
    bool NaN_sign_is_nondet_requested = false;

    /// Whether the payload of a NaN result of an arithmetic operation or
    /// conversion is nondeterministic, as WebAssembly specifies (Numerics,
    /// "NaN Propagation"): if the payloads of all NaN operands are canonical
    /// (only the most significant fraction bit is set), which includes the
    /// case that there are no NaN operands, the result has the canonical
    /// payload; otherwise, its most significant fraction bit is set, and the
    /// other fraction bits are nondeterministic (an "arithmetic NaN"). The
    /// sign is nondeterministic then as well, and the members above that
    /// choose a NaN result do not apply. configt::set_arch sets it for
    /// WebAssembly.
    bool NaN_payload_is_nondet = false;

    /// \return whether a NaN result of an arithmetic operation or
    ///   conversion is not determined by its operands
    ///   (\ref NaN_sign_is_nondet or \ref NaN_payload_is_nondet), so that no
    ///   constant represents it
    bool NaN_result_is_nondet() const
    {
      return NaN_sign_is_nondet || NaN_payload_is_nondet;
    }

    /// Sets the members above that describe NaN results to the rule of the
    /// C compiler of \ref mode for the expressions that it evaluates during
    /// translation: constant expressions, and the initializers of objects
    /// with static or thread storage duration, which ISO 9899:2011 F.8.5
    /// says are initialized as if at translation time. Compilers evaluate
    /// these with their own arithmetic, which does not depend on the
    /// hardware, except that GCC follows the encoding of NaNs of the target
    /// (\ref signalling_NaN_bit_is_one), and which neither
    /// --nan-with-nondet-sign nor WebAssembly makes nondeterministic. The
    /// members that \ref translation_time_NaN_rulet saves are the ones that
    /// this method sets.
    void set_translation_time_NaN_rule();

    void set_16();
    void set_32();
    void set_64();

    // http://www.unix.org/version2/whatsnew/lp64_wp.html
    void set_LP64();  // int=32, long=64, pointer=64
    void set_ILP64(); // int=64, long=64, pointer=64
    void set_LLP64(); // int=32, long=32, pointer=64
    void set_ILP32(); // int=32, long=32, pointer=32
    void set_LP32();  // int=16, long=32, pointer=32

    // minimum alignment (in structs) measured in bytes
    bytest alignment = bytest{0};

    // maximum minimum size of the operands for a machine
    // instruction (in bytes)
    bytest memory_operand_size = bytest{0};

    enum class endiannesst
    {
      NO_ENDIANNESS,
      IS_LITTLE_ENDIAN,
      IS_BIG_ENDIAN
    };
    endiannesst endianness;

    // Order in which compilers evaluate the arguments of a function call.
    // The C and C++ standards leave this order unspecified, but any given
    // compiler/architecture combination uses a fixed order, which is
    // observable when argument expressions have side effects. Empirically
    // confirmed (test programs on native and cross-compiled targets, and
    // via Compiler Explorer): GCC evaluates right-to-left on the x86 family
    // (i386, x86_64, x32) and left-to-right on all other architectures
    // tested (arm64, arm, riscv64, ppc64le, mips64el, s390x, sparc64);
    // Visual Studio evaluates right-to-left on all architectures tested
    // (x86, x64, arm64); Clang evaluates left-to-right on all architectures
    // tested (x86_64, arm64).
    enum class argument_evaluation_ordert
    {
      LEFT_TO_RIGHT,
      RIGHT_TO_LEFT
    };
    argument_evaluation_ordert argument_evaluation_order;

    // whether the architecture set via one of the set_arch_spec_* functions
    // is a member of the x86 family (i386, x86_64, x32); used to compute
    // argument_evaluation_order, including when the compiler flavour changes
    // after the architecture has been configured
    bool arch_is_x86_family = false;

    void set_argument_evaluation_order();

    enum class ost
    {
      NO_OS,
      OS_LINUX,
      OS_MACOS,
      OS_WIN
    };
    ost os;

    static std::string os_to_string(ost);
    static ost string_to_os(const std::string &);

    irep_idt arch;

    /// The operating system as configured by configt::set (e.g., "netbsd"),
    /// which is more specific than \ref os.
    irep_idt os_name;

    // architecture-specific integer value of null pointer constant
    bool NULL_is_zero;

    void set_arch_spec_i386();
    void set_arch_spec_x86_64();
    void set_arch_spec_power(const irep_idt &subarch);
    void set_arch_spec_arm(const irep_idt &subarch);
    void set_arch_spec_alpha();
    void set_arch_spec_mips(const irep_idt &subarch);
    void set_arch_spec_riscv64();
    void set_arch_spec_s390();
    void set_arch_spec_s390x();
    void set_arch_spec_sparc(const irep_idt &subarch);
    void set_arch_spec_ia64();
    void set_arch_spec_x32();
    void set_arch_spec_v850();
    void set_arch_spec_hppa();
    void set_arch_spec_sh4();
    void set_arch_spec_loongarch64();
    void set_arch_spec_emscripten();

    enum class flavourt
    {
      NONE,
      ANSI,
      GCC,
      ARM,
      CLANG,
      VISUAL_STUDIO,
      CODEWARRIOR
    };
    flavourt mode; // the syntax of source files

    enum class preprocessort
    {
      NONE,
      GCC,
      CLANG,
      VISUAL_STUDIO,
      CODEWARRIOR,
      ARM
    };
    preprocessort preprocessor; // the preprocessor to use

    /// Macros to define when preprocessing: the -D options and other
    /// additions made by the tools
    std::list<std::string> defines;
    /// Macros the target architecture predefines, set by the
    /// set_arch_spec_* functions; each call replaces the previous ones.
    /// The preprocessors receive them before \ref defines; with gcc and
    /// clang, the later definition of a macro replaces the earlier one.
    std::list<std::string> arch_defines;
    std::list<std::string> undefines;
    std::list<std::string> preprocessor_options;
    std::list<std::string> include_paths;
    std::list<std::string> include_files;

    enum class libt
    {
      LIB_NONE,
      LIB_FULL
    };
    libt lib;

    bool string_abstraction;
    bool malloc_may_fail = true;

    /// enable debug code in cprover_contracts library
    bool dfcc_debug_lib = false;

    /// use simplified invalid pointer model in cprover_contracts library
    bool simple_invalid_pointer_model = false;

    enum malloc_failure_modet
    {
      malloc_failure_mode_none = 0,
      malloc_failure_mode_return_null = 1,
      malloc_failure_mode_assert_then_assume = 2
    };

    malloc_failure_modet malloc_failure_mode = malloc_failure_mode_return_null;

    static const std::size_t default_object_bits = 8;

    /// Maximum value of argc, which is operating-systems dependent: Windows
    /// limits the number of characters accepte by CreateProcess, and Unix
    /// systems have sysconf(ARG_MAX).
    std::optional<mp_integer> max_argc;
  } ansi_c;

  struct cppt
  {
    /// The C++ standards, in the order of their publication: code may compare
    /// them, e.g. `cpp_standard >= cpp_standardt::CPP11`.
    enum class cpp_standardt
    {
      CPP98,
      CPP03,
      CPP11,
      CPP14,
      CPP17,
      CPP20,
      CPP23
    } cpp_standard;
    static cpp_standardt default_cpp_standard();

    void set_cpp98()
    {
      cpp_standard = cpp_standardt::CPP98;
    }
    void set_cpp03()
    {
      cpp_standard = cpp_standardt::CPP03;
    }
    void set_cpp11()
    {
      cpp_standard = cpp_standardt::CPP11;
    }
    void set_cpp14()
    {
      cpp_standard = cpp_standardt::CPP14;
    }
    void set_cpp17()
    {
      cpp_standard = cpp_standardt::CPP17;
    }
    void set_cpp20()
    {
      cpp_standard = cpp_standardt::CPP20;
    }
    void set_cpp23()
    {
      cpp_standard = cpp_standardt::CPP23;
    }

    static const std::size_t default_object_bits = 8;
  } cpp;

  struct verilogt
  {
    std::list<std::string> include_paths;
  } verilog;

  struct javat
  {
    typedef std::list<std::string> classpatht;
    classpatht classpath;
    irep_idt main_class;

    static const std::size_t default_object_bits = 16;
  } java;

  struct bv_encodingt
  {
    // number of bits to encode heap object addresses
    std::size_t object_bits = 8;
    bool is_object_bits_default = true;
  } bv_encoding;

  // this is the function to start executing
  std::optional<std::string> main;

  void set_arch(const irep_idt &);

  /// Apply the settings that depend on the combination of operating system
  /// (ansi_c.os_name) and architecture (ansi_c.arch), and which override the
  /// architecture's defaults. As \ref set_arch and the
  /// ansi_ct::set_arch_spec_* methods restore those defaults, call this method
  /// again after changing the architecture.
  void set_os_arch_overrides();

  void set_from_symbol_table(const symbol_table_baset &);

  bool set(const cmdlinet &cmdline);

  void set_object_bits_from_symbol_table(const symbol_table_baset &);
  std::string object_bits_info();
  mp_integer max_malloc_size() const;

  static irep_idt this_architecture();
  static irep_idt this_operating_system();

  /// Return the identifier of the program symbol used to
  /// store the current rounding mode.
  static irep_idt rounding_mode_identifier();

private:
  void set_classpath(const std::string &cp);
};

extern configt config;

/// For its lifetime, makes the members of config.ansi_c that describe the
/// NaN results of arithmetic operations and conversions describe the rule of
/// the C compiler for evaluations during translation
/// (configt::ansi_ct::set_translation_time_NaN_rule) rather than the rule
/// of the architecture at execution time. The C front-end creates one while
/// it simplifies constant expressions and static initializers, so that
/// constant folding (ieee_floatt) gives their NaN results the signs and
/// payloads that the compiler gives them.
class translation_time_NaN_rulet
{
public:
  translation_time_NaN_rulet();
  ~translation_time_NaN_rulet();

  translation_time_NaN_rulet(const translation_time_NaN_rulet &) = delete;
  translation_time_NaN_rulet &
  operator=(const translation_time_NaN_rulet &) = delete;

private:
  // the members of config.ansi_c that the constructor changes, as they were
  const bool NaN_operand_propagates;
  const std::uint8_t default_NaN_pattern;
  const bool signalling_NaN_bit_is_one;
  const bool quieting_sets_second_NaN_bit;
  const bool default_NaN_widens_to_default_NaN;
  const bool invalid_product_NaN_has_product_sign;
  const configt::ansi_ct::NaN_2_operand_rulet NaN_2_operand_rule;
  const configt::ansi_ct::NaN_3_operand_rulet NaN_3_operand_rule;
  const configt::ansi_ct::NaN_inf_zero_rulet NaN_inf_zero_rule;
  const bool NaN_sign_is_nondet;
  const bool NaN_payload_is_nondet;
};

#endif // CPROVER_UTIL_CONFIG_H
