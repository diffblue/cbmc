/*******************************************************************\

Module: Unit tests for x86 80-bit extended precision in float_utilst
        and float_bvt

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Compares the results of float_utilst and float_bvt for x86 80-bit extended
/// precision values against reference results computed by x87 hardware, and
/// against results that follow from the definition of the format.

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/ieee_float.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/floatbv/float_bv.h>
#include <solvers/floatbv/float_utils.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

#include <utility>
#include <vector>

namespace
{
enum class x86_opt
{
  ADD,
  SUB,
  MUL,
  DIV,
  LT,
  LE,
  EQ,
  ISNAN,
  ISINF,
  ISNORMAL,
  RINT,
  TO_DOUBLE,
  FROM_DOUBLE
};

struct x86_test_caset
{
  x86_opt op;
  // the 80 value bits of the operands, as hexadecimal numbers
  const char *op0;
  const char *op1;
  // 0: to nearest, 1: downward, 2: upward, 3: towards zero, 4: to nearest
  // with ties away from zero
  int rounding_mode;
  // the bits of a double operand, for FROM_DOUBLE
  const char *double_op;
  // whether the expected result is NaN; the payload is not compared
  bool nan;
  // the expected result: the 80 value bits of a long double, the bits of a
  // double, or 0/1 for predicates
  const char *expected;
};

// Generated using x87 hardware (Intel Xeon Platinum 8124M) with glibc 2.39;
// RINT uses nearbyintl, or roundl for rounding mode 4.  The operands include
// denormals, pseudo-denormals, unnormals, pseudo-NaNs and pseudo-infinities.
const x86_test_caset x86_test_cases[] = {
  {x86_opt::ISNAN,
   "C038ED7222A88201E2A0",
   "4040CE94000000000000",
   1,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::MUL,
   "4022DE94CB8000000000",
   "BFC08000000000000000",
   0,
   "3FF0000000000000",
   0,
   "BFE3DE94CB8000000000"},
  {x86_opt::ISNORMAL,
   "4028CBA48F1170E00000",
   "51F6FFFFFFFFFFFFFFFF",
   0,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::EQ,
   "BFFEFFFFFFFFFFFFFFFE",
   "3FCE800000000000000D",
   3,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::EQ,
   "3FBDFFFFFFFFFFFFFFFF",
   "C035DABD350EFA000000",
   3,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::FROM_DOUBLE,
   "802CAA922A784FAB6F3E",
   "00000000000000000000",
   0,
   "3F1347DE2274EA18",
   0,
   "3FF19A3EF113A750C000"},
  {x86_opt::ADD,
   "403DD74E50452D7C5049",
   "4040FE1DB37D30D0B194",
   1,
   "000FFFFFFFFFFFFF",
   0,
   "40418C83BEC2EB401DCE"},
  {x86_opt::SUB,
   "00000000000000000000",
   "BFBDFFFFFFFFFFFFFFFD",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "3FBDFFFFFFFFFFFFFFFD"},
  {x86_opt::ISNORMAL,
   "BFC7FFFFFFFFFFFFFFFF",
   "00028000000000000006",
   2,
   "12CA3F7062DC08D6",
   0,
   "1"},
  {x86_opt::SUB,
   "01FD8000000000000002",
   "C00FCB2B800000000000",
   1,
   "3FF0000000000000",
   0,
   "400FCB2B800000000000"},
  {x86_opt::RINT,
   "00007FFFFFFFFFFFFFFF",
   "BFE58000000000000002",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::SUB,
   "3FD7C194E02D09E80319",
   "801FB5D0000000000000",
   3,
   "3FF0000000000000",
   0,
   "3FD7C194E02D09E80319"},
  {x86_opt::TO_DOUBLE,
   "BFDDC000000000000000",
   "C004FFFFFFFFFFFFFFFF",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "BDD8000000000000"},
  {x86_opt::ISNAN,
   "3FC88000000000000001",
   "3FD4FFFFFFFFFFFFFFFE",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::ISNORMAL,
   "BFC5F481D77D798C06FE",
   "00004C977A1C05713DC6",
   0,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::LE,
   "3FD0AF13000000000000",
   "4014FFFFFFFFFFFFFFFE",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::FROM_DOUBLE,
   "4000C000000000000000",
   "3FCFD1D800211734BC44",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "3C00FFFFFFFFFFFFF000"},
  {x86_opt::TO_DOUBLE,
   "7FFFD8DA1E83BC2B75CD",
   "403AC547BD77D69F6B10",
   0,
   "99EDD4D14F6B8F60",
   1,
   "7FFB1B43D077856E"},
  {x86_opt::ISNAN,
   "7A8CE3D546797F4BD052",
   "C01F817283BB80000000",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::DIV,
   "C014F2241B9E7F910000",
   "7FFF9968A327402746A4",
   3,
   "3FF0000000000000",
   1,
   "7FFFD968A327402746A4"},
  {x86_opt::DIV,
   "4AA4FFFFFFFFFFFFFFFF",
   "402BF2A4C12BD64C0000",
   0,
   "0000000000000001",
   0,
   "4A78870BBACC8CD0B835"},
  {x86_opt::MUL,
   "403BF67E61CB46711208",
   "80000000000000000000",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "80000000000000000000"},
  {x86_opt::RINT,
   "4028EA13BCFA13000000",
   "40048000000000000002",
   4,
   "3FF0000000000000",
   0,
   "4028EA13BCFA13000000"},
  {x86_opt::EQ,
   "3FC3FFFFFFFFFFFFFFFE",
   "3FDAD0A2AB0800000000",
   2,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::DIV,
   "C01FDB6BA81800000000",
   "C0039800000000000000",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "401BB8C6729AF286BCA2"},
  {x86_opt::ISINF,
   "C0218000000000000000",
   "7FFF0000000000000000",
   0,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::RINT,
   "8000C000000000000000",
   "3FDCFFFFFFFFFFFFFFFF",
   3,
   "0000000000000001",
   0,
   "80000000000000000000"},
  {x86_opt::ISINF,
   "8000FFFFFFFFFFFFFFF9",
   "409B386F73490981ABB6",
   2,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::ISNAN,
   "BFF4E661CEE96DCEA371",
   "4012C000000000000000",
   1,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::RINT,
   "C03EF97DE3FC94362459",
   "BFF5C785F03186D00000",
   4,
   "7FEFFFFFFFFFFFFF",
   0,
   "C03EF97DE3FC94362459"},
  {x86_opt::ISINF,
   "8028EC00000000000000",
   "C00A8000000000000001",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::SUB,
   "C01DFC15756889CF6D5A",
   "7FFFFEA4B651CD12D457",
   0,
   "3FF0000000000000",
   1,
   "7FFFFEA4B651CD12D457"},
  {x86_opt::SUB,
   "C033FA7A8E09EBB86C00",
   "FFFF4000000000000000",
   1,
   "000FFFFFFFFFFFFF",
   1,
   "FFFFC000000000000000"},
  {x86_opt::ISINF,
   "3FEE8000000000000000",
   "3FC293E8605231B0F869",
   1,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::LE,
   "9F4B0000000000000001",
   "403F8000000000000005",
   1,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::ADD,
   "00000000000000000000",
   "BFF1800000000000000D",
   1,
   "7FEFFFFFFFFFFFFF",
   0,
   "BFF1800000000000000D"},
  {x86_opt::ISNORMAL,
   "BFF8FFFFFFFFFFFFFFFF",
   "8000FFFFFFFFFFFFFFFF",
   1,
   "3FF0000000000000",
   0,
   "1"},
  {x86_opt::DIV,
   "3FFFB7A0000000000000",
   "80000000000000000000",
   1,
   "671C82FB335D8671",
   0,
   "FFFF8000000000000000"},
  {x86_opt::SUB,
   "74A87FFFFFFFFFFFFFFE",
   "80008000000000000035",
   1,
   "000FFFFFFFFFFFFF",
   1,
   "FFFFC000000000000000"},
  {x86_opt::SUB,
   "40408000000000000002",
   "3FDAFFFFFFFFFFFFFFFF",
   1,
   "4878E0A9FD846420",
   0,
   "40408000000000000001"},
  {x86_opt::ISNORMAL,
   "40338C611F78C3C4B8A0",
   "7FFF4000000000000000",
   3,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::ADD,
   "BFF0C000000000000000",
   "5EA37FFFFFFFFFFFFFFC",
   1,
   "2A4276E79AD8E8B1",
   1,
   "FFFFC000000000000000"},
  {x86_opt::ISINF,
   "C00FEBC39651CD3C9D6E",
   "FFFF9870FA96997FB916",
   2,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::LT,
   "BFE5F2C1FD2E22000000",
   "E236173D03F9C2000000",
   1,
   "2F5031F8B8FE90A6",
   0,
   "0"},
  {x86_opt::FROM_DOUBLE,
   "00000100000000000000",
   "3FF8FFFFFFFFFFFFFFFD",
   2,
   "000FFFFFFFFFFFFF",
   0,
   "3C00FFFFFFFFFFFFF000"},
  {x86_opt::ISNORMAL,
   "4020800000000000000A",
   "40228000000000000000",
   0,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::ISNAN,
   "3FEF8C99FAD102C20000",
   "002C8000000000000010",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::SUB,
   "C008CC60000000000000",
   "C01FC000000000000000",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "401FBFFFFE6740000000"},
  {x86_opt::ISINF,
   "C02AA468651E00000000",
   "00007FFFFFFFFFFFFFFD",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::LT,
   "800062E0E2CF03965226",
   "3FE5D79818F1C1000000",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::ADD,
   "8000F3E9173CCC2EF6D4",
   "00000000000000000000",
   3,
   "3FF0000000000000",
   0,
   "8001F3E9173CCC2EF6D4"},
  {x86_opt::ADD,
   "C034FFFFFFFFFFFFFFFF",
   "BFC98000000000000007",
   0,
   "DC72F57F3422DC67",
   0,
   "C034FFFFFFFFFFFFFFFF"},
  {x86_opt::LE,
   "BFDCFFFFFFFFFFFFFFFF",
   "80000000000000000000",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::RINT,
   "6395000000000000007F",
   "00007FFFFFFFFFFFFFFF",
   3,
   "0000000000000001",
   1,
   "FFFFC000000000000000"},
  {x86_opt::FROM_DOUBLE,
   "A32C7FFFFFFFFFFFFFFA",
   "C004FFFFFFFFFFFFFFFF",
   1,
   "3FF0000000000000",
   0,
   "3FFF8000000000000000"},
  {x86_opt::RINT,
   "3FBFFFFFFFFFFFFFFFFE",
   "3FD78000000000000001",
   0,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::ISINF,
   "3DF51AF602945AA00000",
   "4010EF4F400000000000",
   0,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::FROM_DOUBLE,
   "C02EA10882EFBF000000",
   "C01B8000000000000001",
   2,
   "3FF0000000000000",
   0,
   "3FFF8000000000000000"},
  {x86_opt::EQ,
   "CA517005D6C17646B25E",
   "3FD2C8B32C7A80000000",
   3,
   "D2D0A6784C82C9DC",
   0,
   "0"},
  {x86_opt::SUB,
   "3FD1FFFFFFFFFFFFFFFD",
   "8000FFFFFFFFFFFFFFFF",
   2,
   "0000000000000001",
   0,
   "3FD1FFFFFFFFFFFFFFFE"},
  {x86_opt::LE,
   "C00FCC00000000000000",
   "8039800000000000007F",
   2,
   "3FF0000000000000",
   0,
   "1"},
  {x86_opt::EQ,
   "8ACAFFFFFFFFFFFFFFFF",
   "7FFF8000000000000000",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::MUL,
   "BFEABA28C528C24A5FB0",
   "8000420088AF38A331E5",
   0,
   "7FEFFFFFFFFFFFFF",
   0,
   "2FFEE63995E"},
  {x86_opt::LT,
   "C029C5FE11D394FB5751",
   "4012DE57FACE460D8C71",
   0,
   "5055AAEAE62992CA",
   0,
   "1"},
  {x86_opt::ADD,
   "BFD5DB2978443ED5C000",
   "0000ACDB3B6164E00000",
   2,
   "000FFFFFFFFFFFFF",
   0,
   "BFD5DB2978443ED5BFFF"},
  {x86_opt::ISNAN,
   "BFC8E9C1F80000000000",
   "401DBB79F0C0E37E5D8A",
   0,
   "5CAF7C5C861B6FD3",
   0,
   "0"},
  {x86_opt::FROM_DOUBLE,
   "00000000000000000000",
   "80000000000000000000",
   1,
   "3FF0000000000000",
   0,
   "3FFF8000000000000000"},
  {x86_opt::RINT,
   "400FC000000000000000",
   "00007FFFFFFFFFFFFFFF",
   2,
   "0000000000000001",
   0,
   "400FC000000000000000"},
  {x86_opt::RINT,
   "3FCCCAC2B05100000000",
   "C00D979F0271329781D8",
   2,
   "3FF0000000000000",
   0,
   "3FFF8000000000000000"},
  {x86_opt::ISNORMAL,
   "C040B891EB26395565FD",
   "00348000000000000001",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::EQ,
   "8000800000000000007A",
   "401B865CCB6800000000",
   1,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::ISINF,
   "80088000000000000000",
   "C02EE5FCA89673340000",
   3,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::EQ,
   "00008000000000000001",
   "C0018000000000000001",
   1,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::ADD,
   "3FDDA28CC3275A0AD3AA",
   "C037FA4D800000000000",
   2,
   "3FF0000000000000",
   0,
   "C037FA4D7FFFFFFFFFFF"},
  {x86_opt::EQ,
   "402D8000000000000000",
   "80000000000000000000",
   3,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::LE,
   "7FFF4000000000000000",
   "C01991FDACABAFE56A3A",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::TO_DOUBLE,
   "C02EB045B075DD1A1082",
   "C01DC834F33C00000000",
   3,
   "3FF0000000000000",
   0,
   "C2E608B60EBBA342"},
  {x86_opt::ISNORMAL,
   "00004517000000000000",
   "0000D5560F168E3AB720",
   2,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::TO_DOUBLE,
   "0000FFFFFFFFFFFFFFFD",
   "0000B0F3BB47D3AEBCA0",
   0,
   "9F2914CA240CF0EF",
   0,
   "0"},
  {x86_opt::MUL,
   "BFEBC000000000000000",
   "400A9D00000000000000",
   1,
   "000FFFFFFFFFFFFF",
   0,
   "BFF6EB80000000000000"},
  {x86_opt::EQ,
   "C014C17AF9B1ED491B00",
   "BFE2A800000000000000",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::ISNORMAL,
   "80008000000000000000",
   "00008000000000000001",
   2,
   "70F4ABBFA695BCEF",
   0,
   "1"},
  {x86_opt::ISINF,
   "403FFFFFFFFFFFFFFFFC",
   "3FFD8000000000000004",
   1,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::ISINF,
   "3FEF8000000000000001",
   "BFD2FFFFFFFFFFFFFFFF",
   3,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::LE,
   "22120FE01E8FE0000000",
   "BFFA8000000000000011",
   0,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::MUL,
   "80008000000000000000",
   "C006FFFFFFFFFFFFFFFE",
   2,
   "3FF0000000000000",
   0,
   "8FFFFFFFFFFFFFFFE"},
  {x86_opt::ISNORMAL,
   "C031970C765C6744959E",
   "C00BCBC3500000000000",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::ISNAN,
   "401FB3EF178691CBE42E",
   "00008000000000000001",
   1,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::ADD,
   "BFE2BFAFCB0000000000",
   "402BF2C6FDBB69540000",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "402BF2C6FDBB6953FFFF"},
  {x86_opt::ISNAN,
   "80000000000000000000",
   "80000000000000000000",
   0,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::LE,
   "80000000000000000000",
   "400FDCDFE6564BC9A816",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::LE,
   "80000000000000000000",
   "401EEFC020FF00000000",
   0,
   "B1E5457C79C86032",
   0,
   "1"},
  {x86_opt::ISINF,
   "C5C2FFFFFFFFFFFFFFFC",
   "F09CF4A54C66FFD09A34",
   2,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::ISNORMAL,
   "BFF58E00000000000000",
   "3FDEC4CFBF83E1D614BA",
   3,
   "3FF0000000000000",
   0,
   "1"},
  {x86_opt::TO_DOUBLE,
   "40108000000000000000",
   "4031ADA1B7AA242AD000",
   1,
   "4E64AEB50BBF6C30",
   0,
   "4100000000000000"},
  {x86_opt::ISNAN,
   "8000FFFFFFFFFFFFFFFE",
   "4019A5CDF99000000000",
   0,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::ISNAN,
   "3FF0800000000000000F",
   "3FD8FFFFFFFFFFFFFFF9",
   2,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::EQ,
   "C0128A1C54706A48A000",
   "0000587788D8B5E5AE84",
   1,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::ISINF,
   "80007FFFFFFFFFFFFFFC",
   "BFF7FFFFFFFFFFFFFFFE",
   1,
   "21EE684546DEA5B3",
   0,
   "0"},
  {x86_opt::ISNAN,
   "C02D8000000000000001",
   "BFBE8000000000000009",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::SUB,
   "00007FFFFFFFFFFFFFFF",
   "0004FFFFFFFFFFFFFFFF",
   0,
   "7FEFFFFFFFFFFFFF",
   0,
   "8004EFFFFFFFFFFFFFFF"},
  {x86_opt::EQ,
   "40068880000000000000",
   "A91104170C2400000000",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::TO_DOUBLE,
   "BFE7B7C0B8B69BAB11BB",
   "401FDBA98D43C0000000",
   1,
   "7FEFFFFFFFFFFFFF",
   0,
   "BE76F81716D37563"},
  {x86_opt::DIV,
   "C02099EBC30320000000",
   "C02F8000000000000001",
   1,
   "7FEFFFFFFFFFFFFF",
   0,
   "3FF099EBC3031FFFFFFE"},
  {x86_opt::ISNAN,
   "80000000000000000000",
   "C020E635E1ECC0000000",
   0,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::ISNORMAL,
   "CFC68000000000000000",
   "00000000000000000000",
   0,
   "7FEFFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::TO_DOUBLE,
   "8040E9083998A66AD438",
   "C01DFFFFFFFFFFFFFFFF",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "8000000000000000"},
  {x86_opt::FROM_DOUBLE,
   "400DAEA5500000000000",
   "3FDDE1711EC000000000",
   1,
   "000FFFFFFFFFFFFF",
   0,
   "3C00FFFFFFFFFFFFF000"},
  {x86_opt::ISINF,
   "BFBDC000000000000000",
   "BFD4A62713C780000000",
   3,
   "1394ABD7EF8142C5",
   0,
   "0"},
  {x86_opt::RINT,
   "A5DAFFFFFFFFFFFFFFFE",
   "B58DF75A9F1F16050000",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "80000000000000000000"},
  {x86_opt::DIV,
   "4024800000000000003F",
   "0000800000000000003A",
   1,
   "000FFFFFFFFFFFFF",
   0,
   "7FFEFFFFFFFFFFFFFFFF"},
  {x86_opt::DIV,
   "7FFFC000000000000000",
   "17818000000000000014",
   3,
   "3FF0000000000000",
   1,
   "7FFFC000000000000000"},
  {x86_opt::ISNORMAL,
   "00003EBF5F0000000000",
   "C039C000000000000000",
   3,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::LE,
   "80038000000000000002",
   "7FFFD321724EEC6E9C6B",
   1,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::ADD,
   "118D0000000000000000",
   "00008A80000000000000",
   3,
   "7FEFFFFFFFFFFFFF",
   1,
   "FFFFC000000000000000"},
  {x86_opt::RINT,
   "00001E809F4280000000",
   "3FE38000000000000004",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::EQ,
   "3FFFFFFFFFFFFFFFFFFC",
   "FFFF4000000000000000",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::ISINF,
   "9CF02F6B58FB4AC55ECF",
   "3FE08323A723D9243F6F",
   3,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::RINT,
   "BFF48000000000000016",
   "C01C8000000000000001",
   0,
   "6D7E05F6CCAF68BC",
   0,
   "80000000000000000000"},
  {x86_opt::EQ,
   "403AAA01EA91EE400000",
   "001DC000000000000000",
   1,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::LE,
   "C29EABC13D11BE268B64",
   "80000000000000000000",
   1,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::TO_DOUBLE,
   "80003218763BE70C4E05",
   "747133C22030E9945E49",
   2,
   "000FFFFFFFFFFFFF",
   0,
   "8000000000000000"},
  {x86_opt::ISNORMAL,
   "4028A06E9CE1E2C00000",
   "4015FFFFFFFFFFFFFFFD",
   2,
   "3FF0000000000000",
   0,
   "1"},
  {x86_opt::RINT,
   "7FFFC000000000000000",
   "3FD0C57C6DED9EEDA7B5",
   3,
   "6A62CAE19CE15B4A",
   1,
   "7FFFC000000000000000"},
  {x86_opt::LT,
   "4038FBB0BD2461C2ABA0",
   "3FDF8000000000000002",
   3,
   "79193CBC5C431972",
   0,
   "0"},
  {x86_opt::MUL,
   "C0028000000000000001",
   "9E068000000000000001",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "1E098000000000000002"},
  {x86_opt::ISNAN,
   "C012FFFFFFFFFFFFFFFF",
   "C00DC000000000000000",
   1,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::MUL,
   "4024B518253D5C000000",
   "401D9FE924AE00000000",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "4042E23DD81AF945594A"},
  {x86_opt::TO_DOUBLE,
   "3FCEDA362470E2B7A437",
   "40308000000000000056",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "3CEB46C48E1C56F4"},
  {x86_opt::EQ,
   "C005A000000000000000",
   "FFFF4000000000000000",
   2,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::MUL,
   "3FDE800000000000000A",
   "C001FFFFFFFFFFFFFFFF",
   1,
   "0000000000000001",
   0,
   "BFE1800000000000000A"},
  {x86_opt::DIV,
   "BFC0D000000000000000",
   "C001FFFFFFFFFFFFFFFE",
   3,
   "3FF0000000000000",
   0,
   "3FBDD000000000000001"},
  {x86_opt::ADD,
   "3FC78000000000000001",
   "4024FFFFFFFFFFFFFFFE",
   3,
   "5F992A942BD5B3AE",
   0,
   "4024FFFFFFFFFFFFFFFE"},
  {x86_opt::LT,
   "00004000000000000000",
   "80000000000000000000",
   1,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::RINT,
   "C005C000000000000000",
   "3FFD8F6846876EC05A00",
   2,
   "0000000000000001",
   0,
   "C005C000000000000000"},
  {x86_opt::ISNORMAL,
   "C003A93BFF074625C000",
   "4018C696CD8000000000",
   0,
   "107B003F26D0387E",
   0,
   "1"},
  {x86_opt::FROM_DOUBLE,
   "3FBE8000000000000001",
   "3FF0841C69A378000000",
   2,
   "000FFFFFFFFFFFFF",
   0,
   "3C00FFFFFFFFFFFFF000"},
  {x86_opt::ISINF,
   "3FFDFFFFFFFFFFFFFFFE",
   "7F45E000000000000000",
   0,
   "DB7640142D046545",
   0,
   "0"},
  {x86_opt::MUL,
   "BFD0FFFFFFFFFFFFFFFF",
   "80003BA0A79D83A598FC",
   0,
   "35CBCCC1E2EF51D7",
   0,
   "EE83"},
  {x86_opt::LE,
   "0020A768000000000000",
   "C038DA46044BD4000000",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::ADD,
   "3FF7FFFFFFFFFFFFFFFD",
   "002FA7F4ADB35AA20000",
   0,
   "0000000000000001",
   0,
   "3FF7FFFFFFFFFFFFFFFD"},
  {x86_opt::ISNORMAL,
   "002BFFFFFFFFFFFFFFFF",
   "3FDE8000000000000005",
   1,
   "58F439582D6328B7",
   0,
   "1"},
  {x86_opt::MUL,
   "2CD84000000000000000",
   "40238000000000000000",
   0,
   "7FEFFFFFFFFFFFFF",
   1,
   "FFFFC000000000000000"},
  {x86_opt::FROM_DOUBLE,
   "3FE9FFFFFFFFFFFFFFFE",
   "C00FF000000000000000",
   1,
   "3FF0000000000000",
   0,
   "3FFF8000000000000000"},
  {x86_opt::LT,
   "7FFF8000000000000000",
   "C3375D7748D125EBB04C",
   3,
   "A4D51C7FE93B16F7",
   0,
   "0"},
  {x86_opt::DIV,
   "F19E5B75100000000000",
   "3FDCD52D8CDD60000000",
   3,
   "7FEFFFFFFFFFFFFF",
   1,
   "FFFFC000000000000000"},
  {x86_opt::DIV,
   "4040D04C68AD8738F34D",
   "402385E891B794000000",
   0,
   "3FF0000000000000",
   0,
   "401CC71B9068E6DAD01C"},
  {x86_opt::ISINF,
   "0000FFFFFFFFFFFFFFFB",
   "40358000000000000000",
   1,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::SUB,
   "3FE18D563F68CC346177",
   "8022EF5F5A522F564894",
   0,
   "0000000000000001",
   0,
   "3FE18D563F68CC346177"},
  {x86_opt::ISINF,
   "BA1F0000000000000000",
   "80000000000000000000",
   1,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::SUB,
   "403D9EF37870E075781A",
   "C006EF80000000000000",
   0,
   "3FF0000000000000",
   0,
   "403D9EF37870E07579F9"},
  {x86_opt::FROM_DOUBLE,
   "3FD6FFFFFFFFFFFFFFFE",
   "6ABDFFFFFFFFFFFFFFFF",
   1,
   "637D6CC79D47C664",
   0,
   "4237EB663CEA3E332000"},
  {x86_opt::RINT,
   "C03D8B4D173012670801",
   "C00DC000000000000000",
   3,
   "0000000000000001",
   0,
   "C03D8B4D173012670800"},
  {x86_opt::TO_DOUBLE,
   "001BFFFFFFFFFFFFFFFF",
   "BFE88000000000000000",
   1,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::LE,
   "A7540000000000000000",
   "BFF1FFFFFFFFFFFFFFFC",
   3,
   "2572055F333FB733",
   0,
   "0"},
  {x86_opt::RINT,
   "00000000000000000000",
   "00000000000000000000",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::SUB,
   "C015800000000000001A",
   "400E8FC4800000000000",
   2,
   "DABEB09AF3B72CB2",
   0,
   "C015811F89000000001A"},
  {x86_opt::RINT,
   "C01BBD1DFC8000000000",
   "00000000000000000000",
   4,
   "72CAF56A386ADFEF",
   0,
   "C01BBD1DFC8000000000"},
  {x86_opt::LE,
   "0000FFFFFFFFFFFFFFFC",
   "8026CE28407DAC0C5D74",
   1,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::MUL,
   "8032ABB88A9A47401200",
   "BFD69AC8389CE5823BC0",
   2,
   "5FDE3F090422ACD6",
   0,
   "9CFA6A30D683BB485"},
  {x86_opt::TO_DOUBLE,
   "FEB551060FE8AB002DBD",
   "400895C0000000000000",
   2,
   "7FEFFFFFFFFFFFFF",
   1,
   "FFF8000000000000"},
  {x86_opt::ADD,
   "FCFDE51CE836FE1B4CA6",
   "00000000000000000000",
   1,
   "8A96A3D4A663C328",
   0,
   "FCFDE51CE836FE1B4CA6"},
  {x86_opt::ADD,
   "4032D3F9F59ECA4DA800",
   "403CFFFFFFFFFFFFFFFE",
   3,
   "BDE6FF62188E059B",
   0,
   "403D801A7F3EB3D949B4"},
  {x86_opt::ADD,
   "003DBBFD34416EE23FAB",
   "401BFFFFFFFFFFFFFFFF",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "401C8000000000000000"},
  {x86_opt::ISINF,
   "BFD5FFFFFFFFFFFFFFFB",
   "3FF98000000000000000",
   2,
   "3FF0000000000000",
   0,
   "0"},
  {x86_opt::DIV,
   "80000000000000000000",
   "3FF48000000000000002",
   0,
   "233D3B6C7599FB0E",
   0,
   "80000000000000000000"},
  {x86_opt::FROM_DOUBLE,
   "BFE18000000000000005",
   "402693ADFA1F3A981F38",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "3C00FFFFFFFFFFFFF000"},
  {x86_opt::MUL,
   "4024A67F33467E51EFFC",
   "C0208A076C724CAAE000",
   2,
   "000FFFFFFFFFFFFF",
   0,
   "C045B38ACB4CCE522F55"},
  {x86_opt::LE,
   "C019FF21D81000000000",
   "C03DD015A16D64FA7DE6",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::LT,
   "0AD03D0A258ECA000000",
   "00000000000000000000",
   2,
   "1DE68CBC7368D8CD",
   0,
   "0"},
  {x86_opt::LT,
   "BFE68000000000000008",
   "7FFF8000000000000000",
   2,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::ISNAN,
   "C28C800000000000000B",
   "340C0000000000000000",
   2,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::ISNORMAL,
   "EB887FFFFFFFFFFFFFFE",
   "C00DC000000000000000",
   0,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::ADD,
   "BFF3FFFFFFFFFFFFFFFD",
   "80000000000000000000",
   2,
   "0000000000000001",
   0,
   "BFF3FFFFFFFFFFFFFFFD"},
  {x86_opt::ISNORMAL,
   "BFD29CC0000000000000",
   "0000931E99F5513E9BFD",
   1,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::ADD,
   "C005CE00000000000000",
   "C014F7980DA09DF36FCA",
   1,
   "8BFEB3F6946FBF5F",
   0,
   "C014F799A9A09DF36FCA"},
  {x86_opt::TO_DOUBLE,
   "00000000000000000000",
   "3FE9D7B9367970C5E8A3",
   1,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::RINT,
   "402EFFFFFFFFFFFFFFFA",
   "40188000000000000007",
   0,
   "7FEFFFFFFFFFFFFF",
   0,
   "402F8000000000000000"},
  {x86_opt::SUB,
   "BFD5C4A6692D52FB1400",
   "BFE4FFFFFFFFFFFFFFFE",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "3FE4FFFE76B32DA55A08"},
  {x86_opt::DIV,
   "C03ED843B09B6FCE6992",
   "FFFF8000000000000000",
   1,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::DIV,
   "69610000000000000001",
   "7FFF4000000000000000",
   2,
   "3FF0000000000000",
   1,
   "FFFFC000000000000000"},
  {x86_opt::ISNAN,
   "FFFF4000000000000000",
   "002D85C690EC93310000",
   0,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::EQ,
   "402B8000000000000001",
   "00000000000000000000",
   3,
   "7C9F029C63006987",
   0,
   "0"},
  {x86_opt::DIV,
   "400B8000000000000013",
   "48B74000000000000000",
   2,
   "000FFFFFFFFFFFFF",
   1,
   "FFFFC000000000000000"},
  {x86_opt::FROM_DOUBLE,
   "0000645CB9EA3F3F3555",
   "3FF08000000000000027",
   2,
   "3FF0000000000000",
   0,
   "3FFF8000000000000000"},
  {x86_opt::ISNORMAL,
   "583B7FFFFFFFFFFFFFFF",
   "8000000000000000006A",
   2,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::ADD,
   "0026FFFFFFFFFFFFFFFD",
   "003F83B64D6F45CA3D30",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "3F83B64DEF45CA3D30"},
  {x86_opt::MUL,
   "FFFF6E07CA7FD2690AC9",
   "BFD3800000000000005D",
   1,
   "7FEFFFFFFFFFFFFF",
   1,
   "FFFFC000000000000000"},
  {x86_opt::FROM_DOUBLE,
   "8028F7E41DA96D57C6C9",
   "D36F0000000000000001",
   3,
   "0000000000000001",
   0,
   "3BCD8000000000000000"},
  {x86_opt::TO_DOUBLE,
   "002D8000000000000000",
   "BFCFFFFFFFFFFFFFFFFF",
   0,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::LT,
   "3FCC83CC49ED2406CA39",
   "3FD0D6F84AAF86E95000",
   0,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::ISNORMAL,
   "3FD7BE31D3DC23B72000",
   "4002F800000000000000",
   0,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::LT,
   "59DEFFFFFFFFFFFFFFFE",
   "C02ABEAE2BDE9BE3421B",
   2,
   "2B65C7C9EEE97B57",
   0,
   "0"},
  {x86_opt::FROM_DOUBLE,
   "BFC5A62227A81C9AD163",
   "8000041751B26A093F7F",
   1,
   "7FEFFFFFFFFFFFFF",
   0,
   "43FEFFFFFFFFFFFFF800"},
  {x86_opt::ISINF,
   "BFBDFFFFFFFFFFFFFFFE",
   "C022C000000000000000",
   2,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::EQ,
   "2192AF520F3B95EC4194",
   "80008000000000000016",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::MUL,
   "3FF3FFFFFFFFFFFFFFFE",
   "0000FFFFFFFFFFFFFFFF",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "20000000000000"},
  {x86_opt::LT,
   "BFECFFFFFFFFFFFFFFFF",
   "00008000000000000000",
   1,
   "17B3F6718A42F0E1",
   0,
   "1"},
  {x86_opt::RINT,
   "B8878000000000000000",
   "401BFFFFFFFFFFFFFFFE",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "80000000000000000000"},
  {x86_opt::MUL,
   "2B49C000000000000000",
   "8000000000000000001E",
   0,
   "F9701D4379D19C44",
   0,
   "80000000000000000000"},
  {x86_opt::ADD,
   "401EF50F55596CC31EEE",
   "3FCEFFFFFFFFFFFFFFFF",
   3,
   "0000000000000001",
   0,
   "401EF50F55596CC31EEE"},
  {x86_opt::LE,
   "3FE1FFFFFFFFFFFFFFFF",
   "3FF9AFA7C00000000000",
   0,
   "3FF0000000000000",
   0,
   "1"},
  {x86_opt::SUB,
   "C015A74A76001F85811C",
   "3FDCFFFFFFFFFFFFFFFB",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "C015A74A76001F85819B"},
  {x86_opt::LT,
   "BFD18000000000000000",
   "00000000000000000000",
   2,
   "91850FEDA36132EE",
   0,
   "1"},
  {x86_opt::LT,
   "402BFFA97B779A640000",
   "40039400000000000000",
   3,
   "ADB0CE93FA583442",
   0,
   "0"},
  {x86_opt::ISNAN,
   "FFFF8000000000000000",
   "40238000000000000000",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::ISNORMAL,
   "C034ABC73F202EBC82B5",
   "400AA15AA525562B9E77",
   2,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::ISNORMAL,
   "80008000000000000001",
   "00000000000000000000",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::LT,
   "401CF7CA07BA00000000",
   "C034800000000000001F",
   2,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::DIV,
   "FFFF4000000000000000",
   "3FBDFFFFFFFFFFFFFFFD",
   0,
   "7FEFFFFFFFFFFFFF",
   1,
   "FFFFC000000000000000"},
  {x86_opt::RINT,
   "403CBFB5E23000000000",
   "C006A800000000000000",
   3,
   "3FF0000000000000",
   0,
   "403CBFB5E23000000000"},
  {x86_opt::ADD,
   "4005A300000000000000",
   "4AA88556E7BDCC460000",
   1,
   "7FEFFFFFFFFFFFFF",
   0,
   "4AA88556E7BDCC460000"},
  {x86_opt::SUB,
   "471009467D5AF2256FAE",
   "4012A873380000000000",
   2,
   "3FF0000000000000",
   1,
   "FFFFC000000000000000"},
  {x86_opt::TO_DOUBLE,
   "C025D57F2E2BFB000000",
   "6613FFFFFFFFFFFFFFFC",
   1,
   "000FFFFFFFFFFFFF",
   0,
   "C25AAFE5C57F6000"},
  {x86_opt::LT,
   "85A9C183181DF4C72ABB",
   "8000D271CC8000000000",
   3,
   "F093ADBCEEB8650F",
   0,
   "1"},
  {x86_opt::RINT,
   "3FFFFFFFFFFFFFFFFFFE",
   "3FFF8000000000000008",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "40008000000000000000"},
  {x86_opt::FROM_DOUBLE,
   "4000F652DA9980000000",
   "7FFF8000000000000000",
   1,
   "3FF0000000000000",
   0,
   "3FFF8000000000000000"},
  {x86_opt::DIV,
   "BFE48000000000000005",
   "0018A228D91AA5D8D11D",
   0,
   "5415455754A15732",
   0,
   "FFCACA12941C901B0A56"},
  {x86_opt::ADD,
   "00000741D93CC6200000",
   "001C8000000000000001",
   0,
   "7FEFFFFFFFFFFFFF",
   0,
   "1C80000000E83B279A"},
  {x86_opt::ADD,
   "24E88000000000000001",
   "00000000000000000000",
   2,
   "0000000000000001",
   0,
   "24E88000000000000001"},
  {x86_opt::ADD,
   "A5D70000000000000079",
   "80000000000000000000",
   1,
   "3FF0000000000000",
   1,
   "FFFFC000000000000000"},
  {x86_opt::FROM_DOUBLE,
   "3FDCBCED300000000000",
   "00368B2C38D38718B3D5",
   1,
   "C41D434D2E8F5371",
   0,
   "C041EA1A69747A9B8800"},
  {x86_opt::ISNORMAL,
   "4002800000000000003B",
   "000687C693A474E5DE92",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::DIV,
   "80088000000000000000",
   "4037905D484CDE513B40",
   3,
   "3FF0000000000000",
   0,
   "800000000000000038BE"},
  {x86_opt::EQ,
   "D7368000000000000000",
   "3FFBBCA10F83920046BF",
   3,
   "6216D302044EF748",
   0,
   "0"},
  {x86_opt::TO_DOUBLE,
   "400CFA10000000000000",
   "C027FDE895E6ED400000",
   0,
   "4DDDDC1C55EED69F",
   0,
   "40CF420000000000"},
  {x86_opt::DIV,
   "80000000000000000000",
   "FFFFC000000000000000",
   0,
   "0000000000000001",
   1,
   "FFFFC000000000000000"},
  {x86_opt::ISNAN,
   "54D439FCD00E30000000",
   "3FC2A6E0080000000000",
   0,
   "000FFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::RINT,
   "C02FF2F18E18AD884000",
   "FFFF899807FBABD1A050",
   1,
   "7FEFFFFFFFFFFFFF",
   0,
   "C02FF2F18E18AD888000"},
  {x86_opt::ISNORMAL,
   "C036D3A2DEE23673AA00",
   "40148000000000000019",
   0,
   "0000000000000001",
   0,
   "1"},
  {x86_opt::FROM_DOUBLE,
   "000C8000000000000003",
   "FFFF0000000000000000",
   3,
   "7FEFFFFFFFFFFFFF",
   0,
   "43FEFFFFFFFFFFFFF800"},
  {x86_opt::ADD,
   "C021FD254A9397212407",
   "8000FFFFFFFFFFFFFFFC",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "C021FD254A9397212407"},
  {x86_opt::EQ,
   "BFC38000000000000001",
   "C0038000000000000004",
   3,
   "000FFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::RINT,
   "000012963FBBAD0EE1C0",
   "C032C752F2FB80000000",
   4,
   "0000000000000001",
   0,
   "0"},
  {x86_opt::LE,
   "3FD0C5E1255E4CE6544B",
   "C01AC000000000000000",
   2,
   "7FEFFFFFFFFFFFFF",
   0,
   "0"},
  {x86_opt::ISINF,
   "C01CB3C9A0A2A8412A00",
   "80000000000000000000",
   1,
   "1E22B7EC0682A4E3",
   0,
   "0"},
  {x86_opt::RINT,
   "BFEDFFFFFFFFFFFFFFFF",
   "4007FFFFFFFFFFFFFFFE",
   2,
   "0000000000000001",
   0,
   "80000000000000000000"},
  {x86_opt::FROM_DOUBLE,
   "C036FFFFFFFFFFFFFFFF",
   "8000000000000000001F",
   2,
   "3FF0000000000000",
   0,
   "3FFF8000000000000000"},
  {x86_opt::ISNORMAL,
   "80008000000000000001",
   "C036E9F0F1562CF57F00",
   1,
   "7FEFFFFFFFFFFFFF",
   0,
   "1"},
  {x86_opt::TO_DOUBLE,
   "400EC000000000000000",
   "3FF7D59BDEF3B7F3CD48",
   0,
   "7FEFFFFFFFFFFFFF",
   0,
   "40E8000000000000"},
};

bool is_float_result(x86_opt op)
{
  return op == x86_opt::ADD || op == x86_opt::SUB || op == x86_opt::MUL ||
         op == x86_opt::DIV || op == x86_opt::RINT ||
         op == x86_opt::TO_DOUBLE || op == x86_opt::FROM_DOUBLE;
}

mp_integer from_hex(const char *hex)
{
  return string2integer(hex, 16);
}

/// \return The stored bits of a floating-point number of format \p spec with
///   the value bits \p value and the storage padding \p padding.
mp_integer stored(
  const ieee_float_spect &spec,
  const mp_integer &value,
  const mp_integer &padding)
{
  return value + padding * power(2, spec.value_width());
}

/// \return The storage paddings to test for \p spec: zero, and, if the
///   storage has padding, a padding with only its least significant bit set
///   (the bit right above the sign bit), and one with its most significant bit
///   set (the top bit of the storage).
std::vector<mp_integer> paddings(const ieee_float_spect &spec)
{
  if(spec.width() == spec.value_width())
    return {0};
  return {0, 1, power(2, spec.width() - spec.value_width()) - 3};
}

/// Checks \p result (the bits of a floating-point number of format \p spec,
/// or 0/1 for predicates) against the expectation of \p test_case, where the
/// storage padding of the first operand is \p padding0.
void check_result(
  const x86_test_caset &test_case,
  const ieee_float_spect &spec,
  const mp_integer &padding0,
  const mp_integer &result)
{
  INFO(
    "op " << static_cast<int>(test_case.op) << " " << test_case.op0 << " "
          << test_case.op1 << " mode " << test_case.rounding_mode
          << ": expected " << test_case.expected << ", got "
          << integer2string(result, 16));
  if(!is_float_result(test_case.op))
  {
    REQUIRE(result == from_hex(test_case.expected));
    return;
  }

  // The padding of the storage is not part of the value.
  const mp_integer value = result % power(2, spec.value_width());
  const mp_integer padding = result / power(2, spec.value_width());
  if(test_case.op == x86_opt::RINT)
  {
    // round_to_integral keeps the padding of its operand, and returns a NaN
    // operand unchanged.
    REQUIRE(padding == padding0);
    if(test_case.nan)
    {
      ieee_float_valuet unpacked{spec};
      unpacked.unpack(result);
      REQUIRE(unpacked.is_NaN());
      return;
    }
  }
  else
  {
    // The other operations build their result using pack, which writes
    // zeros to the padding, and encodes NaN as ieee_float_valuet::pack does.
    REQUIRE(padding == 0);
    if(test_case.nan)
    {
      REQUIRE(result == ieee_float_valuet::NaN(spec).pack());
      return;
    }
  }

  REQUIRE(value == from_hex(test_case.expected));
}

mp_integer get_bits(const propt &prop, const bvt &bv)
{
  mp_integer result = 0;
  for(std::size_t i = bv.size(); i > 0; --i)
    result = result * 2 + (prop.l_get(bv[i - 1]).is_true() ? 1 : 0);
  return result;
}

/// Bit-blasts floating-point operations of format \p spec with float_utilst,
/// rounding to nearest, ties to even, unless the rounding mode is changed.
class float_utils_evaluatort
{
public:
  explicit float_utils_evaluatort(const ieee_float_spect &_spec)
    : spec(_spec), satcheck{null_message_handler}, bv_utils{satcheck}
  {
    float_utils.spec = spec;
  }

  /// \return The literals of the number with the value bits \p value and the
  ///   storage padding \p padding.
  bvt constant(const mp_integer &value, const mp_integer &padding = 0)
  {
    return bv_utils.build_constant(stored(spec, value, padding), spec.width());
  }

  /// \return The value of the literals \p bv.
  mp_integer get(const bvt &bv)
  {
    REQUIRE(satcheck.prop_solve() == propt::resultt::P_SATISFIABLE);
    return get_bits(satcheck, bv);
  }

  /// \return The value of the literal \p l, 0 or 1.
  mp_integer get(literalt l)
  {
    return get(bvt{l});
  }

  const ieee_float_spect spec;
  satcheckt satcheck;
  bv_utilst bv_utils;
  // conversion changes float_utils.spec to the destination format
  float_utilst float_utils{satcheck};
};

/// Bit-blasts \p expr with boolbvt.
/// \return The value of \p expr: 0 or 1 for a Boolean expression, and its
///   bits otherwise.
mp_integer evaluate(const exprt &expr)
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  satcheckt satcheck{null_message_handler};
  boolbvt solver{ns, satcheck, null_message_handler};

  const bool is_bool = expr.is_boolean();
  const std::size_t width =
    is_bool ? 1 : to_bitvector_type(expr.type()).get_width();
  const typet result_type =
    is_bool ? typet{bool_typet{}} : typet{unsignedbv_typet{width}};
  const symbol_exprt r{"r", result_type};
  solver.set_to_true(equal_exprt{
    r,
    is_bool
      ? expr
      : typecast_exprt{typecast_exprt{expr, bv_typet{width}}, result_type}});
  REQUIRE(solver() == decision_proceduret::resultt::D_SATISFIABLE);
  const exprt value = solver.get(r);
  if(is_bool)
    return value.is_true() ? 1 : 0;
  return numeric_cast_v<mp_integer>(to_constant_expr(value));
}

/// \return The constant of format \p spec with the value bits \p value and
///   the storage padding \p padding.
constant_exprt make_constant(
  const ieee_float_spect &spec,
  const mp_integer &value,
  const mp_integer &padding = 0)
{
  return constant_exprt{
    integer2bvrep(stored(spec, value, padding), spec.width()), spec.to_type()};
}

/// Runs \p test_case through float_utilst, with operands stored in the
/// storage of \p spec, whose padding is set to \p padding0 and \p padding1,
/// respectively.
void check_float_utils(
  const x86_test_caset &test_case,
  const ieee_float_spect &spec,
  const mp_integer &padding0,
  const mp_integer &padding1)
{
  float_utils_evaluatort evaluator{spec};
  float_utilst &float_utils = evaluator.float_utils;
  float_utils.rounding_mode_bits.set(
    static_cast<ieee_floatt::rounding_modet>(test_case.rounding_mode));

  const bvt op0 = evaluator.constant(from_hex(test_case.op0), padding0);
  const bvt op1 = evaluator.constant(from_hex(test_case.op1), padding1);
  using relt = float_utilst::relt;

  bvt result;
  ieee_float_spect result_spec = spec;
  switch(test_case.op)
  {
  case x86_opt::ADD:
    result = float_utils.add(op0, op1);
    break;
  case x86_opt::SUB:
    result = float_utils.sub(op0, op1);
    break;
  case x86_opt::MUL:
    result = float_utils.mul(op0, op1);
    break;
  case x86_opt::DIV:
    result = float_utils.div(op0, op1);
    break;
  case x86_opt::LT:
    result = {float_utils.relation(op0, relt::LT, op1)};
    break;
  case x86_opt::LE:
    result = {float_utils.relation(op0, relt::LE, op1)};
    break;
  case x86_opt::EQ:
    result = {float_utils.relation(op0, relt::EQ, op1)};
    break;
  case x86_opt::ISNAN:
    result = {float_utils.is_NaN(op0)};
    break;
  case x86_opt::ISINF:
    result = {float_utils.is_infinity(op0)};
    break;
  case x86_opt::ISNORMAL:
    result = {float_utils.is_normal(op0)};
    break;
  case x86_opt::RINT:
    result = float_utils.round_to_integral(op0);
    break;
  case x86_opt::TO_DOUBLE:
    result_spec = ieee_float_spect::double_precision();
    result = float_utils.conversion(op0, result_spec);
    break;
  case x86_opt::FROM_DOUBLE:
    float_utils.spec = ieee_float_spect::double_precision();
    result = float_utils.conversion(
      evaluator.bv_utils.build_constant(from_hex(test_case.double_op), 64),
      spec);
    break;
  }

  check_result(test_case, result_spec, padding0, evaluator.get(result));
}

/// Runs \p test_case through float_bvt, bit-blasting the resulting
/// expression, with operands stored in the storage of \p spec, whose padding
/// is set to \p padding0 and \p padding1, respectively.
void check_float_bv(
  const x86_test_caset &test_case,
  const ieee_float_spect &spec,
  const mp_integer &padding0,
  const mp_integer &padding1)
{
  const constant_exprt op0 =
    make_constant(spec, from_hex(test_case.op0), padding0);
  const constant_exprt op1 =
    make_constant(spec, from_hex(test_case.op1), padding1);
  const exprt rm = from_integer(test_case.rounding_mode, signedbv_typet{32});
  using relt = float_bvt::relt;

  float_bvt float_bv;
  exprt result;
  ieee_float_spect result_spec = spec;
  switch(test_case.op)
  {
  case x86_opt::ADD:
    result = float_bv.add_sub(false, op0, op1, rm, spec);
    break;
  case x86_opt::SUB:
    result = float_bv.add_sub(true, op0, op1, rm, spec);
    break;
  case x86_opt::MUL:
    result = float_bv.mul(op0, op1, rm, spec);
    break;
  case x86_opt::DIV:
    result = float_bv.div(op0, op1, rm, spec);
    break;
  case x86_opt::LT:
    result = float_bvt::relation(op0, relt::LT, op1, spec);
    break;
  case x86_opt::LE:
    result = float_bvt::relation(op0, relt::LE, op1, spec);
    break;
  case x86_opt::EQ:
    result = float_bvt::relation(op0, relt::EQ, op1, spec);
    break;
  case x86_opt::ISNAN:
    result = float_bvt::isnan(op0, spec);
    break;
  case x86_opt::ISINF:
    result = float_bvt::isinf(op0, spec);
    break;
  case x86_opt::ISNORMAL:
    result = float_bvt::isnormal(op0, spec);
    break;
  case x86_opt::RINT:
    result = float_bv.round_to_integral(op0, rm, spec);
    break;
  case x86_opt::TO_DOUBLE:
    result_spec = ieee_float_spect::double_precision();
    result = float_bv.conversion(op0, rm, spec, result_spec);
    break;
  case x86_opt::FROM_DOUBLE:
  {
    const auto double_spec = ieee_float_spect::double_precision();
    const constant_exprt d{
      integer2bvrep(from_hex(test_case.double_op), 64), double_spec.to_type()};
    result = float_bv.conversion(d, rm, double_spec, spec);
    break;
  }
  }

  check_result(test_case, result_spec, padding0, evaluate(result));
}

const ieee_float_spect x86_specs[] = {
  ieee_float_spect::x86_80(),
  ieee_float_spect::x86_96(),
  ieee_float_spect::x86_128()};

/// \return The rounding mode \p rm as an operand of float_bvt.
exprt rounding_mode(ieee_floatt::rounding_modet rm)
{
  return from_integer(rm, signedbv_typet{32});
}
} // namespace

TEST_CASE(
  "float_utilst and float_bvt on x86 80-bit extended precision",
  "[core][solvers][floatbv][x86_extended]")
{
  for(const auto &spec : x86_specs)
  {
    // The padding of the storage is not part of the value, and is ignored,
    // also when the operands have different paddings.
    for(const auto &padding0 : paddings(spec))
    {
      for(const auto &padding1 : paddings(spec))
      {
        for(const auto &test_case : x86_test_cases)
        {
          check_float_utils(test_case, spec, padding0, padding1);
          check_float_bv(test_case, spec, padding0, padding1);
        }
      }
    }
  }
}

// The expected results of the following test cases follow from the
// definition of the format (see ieee_float_spect and ieee_float_valuet), as
// described in the comments, and are not taken from hardware.  Where
// ieee_float_valuet or ieee_floatt implement the same operation, the test
// cases check that they agree.

TEST_CASE(
  "x86 extended: comparisons ignore padding and identify pseudo-denormals",
  "[core][solvers][floatbv][x86_extended]")
{
  struct comparisont
  {
    const char *op0;
    const char *op1;
    bool eq, lt, le;
  };

  const comparisont comparisons[] = {
    // 1 and 1
    {"3FFF8000000000000000", "3FFF8000000000000000", true, false, true},
    // +0 and -0
    {"00000000000000000000", "80000000000000000000", true, false, true},
    {"80000000000000000000", "00000000000000000000", true, false, true},
    // A pseudo-denormal (exponent 0, J-bit set) and the encoding with
    // exponent 1, which has the same value, 2^(1-bias) * 1.fraction.
    {"00008000000000000123", "00018000000000000123", true, false, true},
    {"00018000000000000123", "00008000000000000123", true, false, true},
    {"80008000000000000123", "80018000000000000123", true, false, true},
    // A denormal (J-bit clear) is smaller than a pseudo-denormal.
    {"00000000000000000123", "00008000000000000123", false, true, true},
    {"00008000000000000123", "00000000000000000123", false, false, false},
    // A pseudo-denormal is smaller than the next larger normal number.
    {"00008000000000000123", "00018000000000000124", false, true, true},
    {"80008000000000000123", "80018000000000000124", false, false, false},
    // 1 < 2 and -1 < 1
    {"3FFF8000000000000000", "40008000000000000000", false, true, true},
    {"BFFF8000000000000000", "3FFF8000000000000000", false, true, true},
    // NaN compares to nothing, including unnormals, which are NaN.
    {"7FFFC000000000000000", "7FFFC000000000000000", false, false, false},
    {"3FFF0000000000000000", "3FFF8000000000000000", false, false, false},
  };

  using utils_relt = float_utilst::relt;
  using bv_relt = float_bvt::relt;

  for(const auto &spec : x86_specs)
  {
    for(const auto &comparison : comparisons)
    {
      const mp_integer value0 = from_hex(comparison.op0);
      const mp_integer value1 = from_hex(comparison.op1);

      for(const auto &padding0 : paddings(spec))
      {
        for(const auto &padding1 : paddings(spec))
        {
          INFO(
            comparison.op0 << " " << comparison.op1 << " width " << spec.width()
                           << " paddings " << padding0 << " " << padding1);

          ieee_float_valuet constant0{spec};
          constant0.unpack(stored(spec, value0, padding0));
          ieee_float_valuet constant1{spec};
          constant1.unpack(stored(spec, value1, padding1));
          REQUIRE(constant0.ieee_equal(constant1) == comparison.eq);
          REQUIRE((constant0 < constant1) == comparison.lt);
          REQUIRE((constant0 <= constant1) == comparison.le);

          float_utils_evaluatort evaluator{spec};
          const bvt bv0 = evaluator.constant(value0, padding0);
          const bvt bv1 = evaluator.constant(value1, padding1);
          float_utilst &float_utils = evaluator.float_utils;
          REQUIRE(
            evaluator.get(float_utils.relation(bv0, utils_relt::EQ, bv1)) ==
            comparison.eq);
          REQUIRE(
            evaluator.get(float_utils.relation(bv0, utils_relt::LT, bv1)) ==
            comparison.lt);
          REQUIRE(
            evaluator.get(float_utils.relation(bv0, utils_relt::LE, bv1)) ==
            comparison.le);

          const constant_exprt expr0 = make_constant(spec, value0, padding0);
          const constant_exprt expr1 = make_constant(spec, value1, padding1);
          REQUIRE(
            evaluate(float_bvt::relation(expr0, bv_relt::EQ, expr1, spec)) ==
            comparison.eq);
          REQUIRE(
            evaluate(float_bvt::is_equal(expr0, expr1, spec)) == comparison.eq);
          REQUIRE(
            evaluate(float_bvt::relation(expr0, bv_relt::LT, expr1, spec)) ==
            comparison.lt);
          REQUIRE(
            evaluate(float_bvt::relation(expr0, bv_relt::LE, expr1, spec)) ==
            comparison.le);
        }
      }
    }
  }
}

TEST_CASE(
  "x86 extended: float_utilst and float_bvt encode NaN as ieee_float_valuet",
  "[core][solvers][floatbv][x86_extended]")
{
  const auto double_spec = ieee_float_spect::double_precision();

  for(const auto &spec :
      {ieee_float_spect::x86_80(),
       ieee_float_spect::x86_96(),
       ieee_float_spect::x86_128(),
       double_spec})
  {
    INFO("width " << spec.width());
    const mp_integer expected = ieee_float_valuet::NaN(spec).pack();
    // For x86 extended, the quiet NaN with the J-bit and the most significant
    // fraction bit (the quiet bit) set, a clear sign, and zero padding; for
    // IEEE formats, exponent all ones and fraction 1.
    REQUIRE(
      expected ==
      from_hex(
        spec.x86_extended ? "7FFFC000000000000000" : "7FF0000000000001"));

    const mp_integer zero = 0;
    const mp_integer one = ieee_float_valuet::one(spec).pack();
    const mp_integer plus_inf = ieee_float_valuet::plus_infinity(spec).pack();
    const mp_integer minus_inf = ieee_float_valuet::minus_infinity(spec).pack();
    // For x86 extended, an unnormal, which is an invalid operand; for IEEE
    // formats, a NaN with a different payload.
    const mp_integer invalid =
      from_hex(spec.x86_extended ? "3FFF0000000000000001" : "FFF8000000000123");
    const exprt rm = rounding_mode(ieee_floatt::ROUND_TO_EVEN);

    for(const auto &padding : paddings(spec))
    {
      {
        float_utils_evaluatort evaluator{spec};
        float_utilst &float_utils = evaluator.float_utils;
        // pack of a NaN
        REQUIRE(
          evaluator.get(float_utils.build_constant(
            ieee_float_valuet::NaN(spec))) == expected);
        REQUIRE(
          evaluator.get(float_utils.div(
            evaluator.constant(zero, padding),
            evaluator.constant(zero, padding))) == expected);
        REQUIRE(
          evaluator.get(float_utils.add(
            evaluator.constant(plus_inf, padding),
            evaluator.constant(minus_inf, padding))) == expected);
        REQUIRE(
          evaluator.get(float_utils.mul(
            evaluator.constant(invalid, padding),
            evaluator.constant(one, padding))) == expected);
      }
      {
        float_utils_evaluatort evaluator{double_spec};
        REQUIRE(
          evaluator.get(evaluator.float_utils.conversion(
            evaluator.constant(from_hex("7FF8000000000000")), spec)) ==
          expected);
      }

      float_bvt float_bv;
      REQUIRE(
        evaluate(float_bv.div(
          make_constant(spec, zero, padding),
          make_constant(spec, zero, padding),
          rm,
          spec)) == expected);
      REQUIRE(
        evaluate(float_bv.add_sub(
          false,
          make_constant(spec, plus_inf, padding),
          make_constant(spec, minus_inf, padding),
          rm,
          spec)) == expected);
      REQUIRE(
        evaluate(float_bv.mul(
          make_constant(spec, invalid, padding),
          make_constant(spec, one, padding),
          rm,
          spec)) == expected);
      REQUIRE(
        evaluate(float_bv.conversion(
          make_constant(double_spec, from_hex("7FF8000000000000")),
          rm,
          double_spec,
          spec)) == expected);
    }
  }
}

TEST_CASE(
  "x86 extended: sign bit, negation, absolute value, and zero test",
  "[core][solvers][floatbv][x86_extended]")
{
  struct valuet
  {
    const char *bits;
    bool sign;
    bool zero;
  };

  const valuet values[] = {
    {"3FFF8000000000000000", false, false}, // 1
    {"BFFF8000000000000000", true, false},  // -1
    {"00000000000000000000", false, true},  // +0
    {"80000000000000000000", true, true},   // -0
    {"00000000000000000001", false, false}, // the smallest denormal
    {"80008000000000000000", true, false},  // a pseudo-denormal, -2^(1-bias)
    {"40000000000000000000", false, false}, // an unnormal (NaN)
  };

  // the sign bit is the most significant bit of the value
  const mp_integer sign_bit = power(2, 79);

  for(const auto &spec : x86_specs)
  {
    REQUIRE(power(2, spec.sign_index()) == sign_bit);

    for(const auto &padding : paddings(spec))
    {
      for(const auto &value : values)
      {
        INFO(value.bits << " width " << spec.width() << " padding " << padding);
        const mp_integer bits = from_hex(value.bits);
        const mp_integer negated =
          value.sign ? bits - sign_bit : bits + sign_bit;
        const mp_integer absolute = value.sign ? bits - sign_bit : bits;
        const constant_exprt expr = make_constant(spec, bits, padding);

        // boolbvt's ID_sign, and float_bvt::sign_bit via float_bvt::convert
        REQUIRE(evaluate(sign_exprt{expr}) == value.sign);
        REQUIRE(evaluate(float_bv(sign_exprt{expr})) == value.sign);

        // Negation and absolute value change the sign bit only, and keep the
        // padding of the operand.
        REQUIRE(
          evaluate(float_bvt::negation(expr, spec)) ==
          stored(spec, negated, padding));
        REQUIRE(
          evaluate(float_bvt::abs(expr, spec)) ==
          stored(spec, absolute, padding));

        REQUIRE(evaluate(float_bvt::is_zero(expr)) == value.zero);

        float_utils_evaluatort evaluator{spec};
        float_utilst &float_utils = evaluator.float_utils;
        const bvt bv = evaluator.constant(bits, padding);
        REQUIRE(evaluator.get(float_utils.sign_bit(bv)) == value.sign);
        REQUIRE(
          evaluator.get(float_utils.negate(bv)) ==
          stored(spec, negated, padding));
        REQUIRE(
          evaluator.get(float_utils.abs(bv)) ==
          stored(spec, absolute, padding));
        REQUIRE(evaluator.get(float_utils.is_zero(bv)) == value.zero);
      }
    }
  }
}

TEST_CASE(
  "x86 extended: conversions from and to integers",
  "[core][solvers][floatbv][x86_extended]")
{
  // An integer, its width, whether it is signed, and the value bits of its
  // x86 extended precision value, rounded to nearest, ties to even.
  struct from_integert
  {
    mp_integer integer;
    std::size_t width;
    bool is_signed;
    const char *value;
  };

  const std::vector<from_integert> from_integers = {
    {0, 64, true, "00000000000000000000"},
    // -5 = -1.01b * 2^2
    {-5, 64, true, "C001A000000000000000"},
    // -2^63
    {-power(2, 63), 64, true, "C03E8000000000000000"},
    // 2^63 - 1 has 63 significant bits, which the 64-bit significand holds
    {power(2, 63) - 1, 64, true, "403DFFFFFFFFFFFFFFFE"},
    // 2^64 - 1 has 64 significant bits
    {power(2, 64) - 1, 64, false, "403EFFFFFFFFFFFFFFFF"},
    // 2^64 + 1 and 2^64 + 3 have 65 significant bits; the dropped bit is a
    // tie, which rounds to the even significand
    {power(2, 64) + 1, 66, true, "403F8000000000000000"},
    {power(2, 64) + 3, 66, true, "403F8000000000000002"},
  };

  // The value bits of an x86 extended precision value, and the 64-bit signed
  // integer it converts to, rounding towards zero.
  struct to_integert
  {
    const char *value;
    mp_integer integer;
  };

  const std::vector<to_integert> to_integers = {
    // -5.75 = -1.0111b * 2^2
    {"C001B800000000000000", -5},
    // 2^62
    {"403D8000000000000000", power(2, 62)},
    // -2^63
    {"C03E8000000000000000", -power(2, 63)},
    // 0.5
    {"3FFE8000000000000000", 0},
    // a pseudo-denormal, 2^(1-bias)
    {"00008000000000000000", 0},
  };

  const exprt round_to_even = rounding_mode(ieee_floatt::ROUND_TO_EVEN);
  const exprt round_to_zero = rounding_mode(ieee_floatt::ROUND_TO_ZERO);

  for(const auto &spec : x86_specs)
  {
    for(const auto &test : from_integers)
    {
      INFO(test.integer << " width " << spec.width());
      const mp_integer expected = from_hex(test.value);

      ieee_floatt constant{spec, ieee_floatt::ROUND_TO_EVEN};
      constant.from_integer(test.integer);
      REQUIRE(constant.pack() == expected);

      float_utils_evaluatort evaluator{spec};
      const bvt integer_bv =
        evaluator.bv_utils.build_constant(test.integer, test.width);
      REQUIRE(
        evaluator.get(
          test.is_signed ? evaluator.float_utils.from_signed_integer(integer_bv)
                         : evaluator.float_utils.from_unsigned_integer(
                             integer_bv)) == expected);

      float_bvt float_bv;
      const exprt integer_expr =
        test.is_signed
          ? from_integer(test.integer, signedbv_typet{test.width})
          : from_integer(test.integer, unsignedbv_typet{test.width});
      REQUIRE(
        evaluate(
          test.is_signed
            ? float_bv.from_signed_integer(integer_expr, round_to_even, spec)
            : float_bv.from_unsigned_integer(
                integer_expr, round_to_even, spec)) == expected);
    }

    for(const auto &padding : paddings(spec))
    {
      for(const auto &test : to_integers)
      {
        INFO(test.value << " width " << spec.width() << " padding " << padding);
        const mp_integer value = from_hex(test.value);
        // the bits of a 64-bit signed integer
        const mp_integer expected =
          test.integer < 0 ? test.integer + power(2, 64) : test.integer;

        ieee_float_valuet constant{spec};
        constant.unpack(stored(spec, value, padding));
        REQUIRE(constant.to_integer() == test.integer);

        float_utils_evaluatort evaluator{spec};
        evaluator.float_utils.rounding_mode_bits.set(
          ieee_floatt::ROUND_TO_ZERO);
        REQUIRE(
          evaluator.get(evaluator.float_utils.to_signed_integer(
            evaluator.constant(value, padding), 64)) == expected);

        REQUIRE(
          evaluate(float_bvt::to_signed_integer(
            make_constant(spec, value, padding), 64, round_to_zero, spec)) ==
          expected);
      }
    }
  }
}

TEST_CASE(
  "x86 extended: conversions between storage widths",
  "[core][solvers][floatbv][x86_extended]")
{
  const char *const NaN = "7FFFC000000000000000";

  // The value bits of the source, and of the canonical result.
  const std::pair<const char *, const char *> conversions[] = {
    {"3FFF8000000000000000", "3FFF8000000000000000"}, // 1
    {"80000000000000000000", "80000000000000000000"}, // -0
    {"00000000000000000123", "00000000000000000123"}, // a denormal
    {"7FFEFFFFFFFFFFFFFFFF", "7FFEFFFFFFFFFFFFFFFF"}, // the largest number
    {"FFFF8000000000000000", "FFFF8000000000000000"}, // -infinity
    // a pseudo-denormal is converted to the encoding with exponent 1
    {"00008000000000000123", "00018000000000000123"},
    // NaN, including invalid operands, become the default NaN
    {"3FFF0000000000000001", NaN}, // an unnormal
    {"7FFF0000000000000001", NaN}, // a pseudo-NaN
    {"FFFFC000000000000123", NaN}, // a negative NaN with a payload
  };

  const auto x86_80 = ieee_float_spect::x86_80();
  const auto x86_96 = ieee_float_spect::x86_96();
  const auto x86_128 = ieee_float_spect::x86_128();

  const std::pair<ieee_float_spect, ieee_float_spect> specs[] = {
    {x86_96, x86_128}, {x86_128, x86_96}, {x86_80, x86_128}, {x86_128, x86_80}};

  const exprt round_to_even = rounding_mode(ieee_floatt::ROUND_TO_EVEN);

  for(const auto &spec_pair : specs)
  {
    const ieee_float_spect &src_spec = spec_pair.first;
    const ieee_float_spect &dest_spec = spec_pair.second;

    for(const auto &padding : paddings(src_spec))
    {
      for(const auto &conversion : conversions)
      {
        INFO(
          conversion.first << " from width " << src_spec.width() << " to width "
                           << dest_spec.width() << " padding " << padding);
        const mp_integer src = from_hex(conversion.first);
        // the result has zero padding
        const mp_integer expected = from_hex(conversion.second);

        ieee_floatt constant{src_spec, ieee_floatt::ROUND_TO_EVEN};
        constant.unpack(stored(src_spec, src, padding));
        constant.change_spec(dest_spec);
        // Unlike the solvers, ieee_float_valuet keeps the sign of a NaN, as
        // it does for the IEEE formats.
        if(expected == from_hex(NaN))
          REQUIRE(constant.is_NaN());
        else
          REQUIRE(constant.pack() == expected);

        float_utils_evaluatort evaluator{src_spec};
        REQUIRE(
          evaluator.get(evaluator.float_utils.conversion(
            evaluator.constant(src, padding), dest_spec)) == expected);

        float_bvt float_bv;
        REQUIRE(
          evaluate(float_bv.conversion(
            make_constant(src_spec, src, padding),
            round_to_even,
            src_spec,
            dest_spec)) == expected);
      }
    }
  }
}
