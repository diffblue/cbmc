/*******************************************************************\

Module: Loop Sketches

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Sketches of loops that change little when a loop changes little

#include "loop_sketch.h"

#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/symbol.h>

#include <algorithm>
#include <array>
#include <limits>
#include <map>
#include <optional>
#include <vector>

namespace
{
/// Combines 64-bit values into a hash that does not depend on the platform,
/// using the finaliser of SplitMix64 as mixing function.
class hashert
{
public:
  static constexpr std::uint64_t golden_ratio = 0x9e3779b97f4a7c15;

  static std::uint64_t mix(std::uint64_t z)
  {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
    z = (z ^ (z >> 27)) * 0x94d049bb133111eb;
    return z ^ (z >> 31);
  }

  void add(std::uint64_t value)
  {
    state = mix(state ^ value) + golden_ratio;
  }

  void add(const std::string &value)
  {
    // pack the bytes into 64-bit words in a platform-independent way
    std::uint64_t word = 0;
    std::size_t bytes_in_word = 0;
    for(const unsigned char c : value)
    {
      word |= std::uint64_t{c} << (8 * bytes_in_word);
      if(++bytes_in_word == 8)
      {
        add(word);
        word = 0;
        bytes_in_word = 0;
      }
    }
    add(word);
    add(std::uint64_t{value.size()});
  }

  std::uint64_t get() const
  {
    return mix(state);
  }

private:
  std::uint64_t state = golden_ratio;
};

/// Computes the fingerprints of instructions as documented for
/// \ref loop_sketch.
class fingerprintt
{
public:
  explicit fingerprintt(const namespacet &ns) : ns(ns)
  {
  }

  std::uint64_t operator()(const goto_programt::instructiont &instruction)
  {
    hashert hasher;
    hasher.add(static_cast<std::uint64_t>(instruction.type()));
    if(instruction.has_condition())
      hash(hasher, instruction.condition());
    hash(hasher, instruction.code());
    return hasher.get();
  }

private:
  const namespacet &ns;

  // Markers that make the sequence of hashed values unambiguous.
  enum class markert : std::uint64_t
  {
    IREP = 1,
    GLOBAL_SYMBOL,
    LOCAL_SYMBOL
  };

  static void add(hashert &hasher, markert marker)
  {
    hasher.add(static_cast<std::uint64_t>(marker));
  }

  void hash(hashert &hasher, const irept &irep) const;
};

void fingerprintt::hash(hashert &hasher, const irept &irep) const
{
  add(hasher, markert::IREP);
  hasher.add(id2string(irep.id()));

  if(irep.id() == ID_symbol)
  {
    // Functions and variables with static lifetime are identified by their
    // base names, which are not affected by renaming upon linking or by
    // scopes. Local variables are not identified at all.
    const symbolt *symbol = nullptr;
    if(
      !ns.lookup(irep.get(ID_identifier), symbol) &&
      (symbol->type.id() == ID_code || symbol->is_static_lifetime))
    {
      add(hasher, markert::GLOBAL_SYMBOL);
      hasher.add(id2string(
        symbol->base_name.empty() ? symbol->name : symbol->base_name));
    }
    else
      add(hasher, markert::LOCAL_SYMBOL);
  }

  // Named sub-trees are visited in the textual order of their names, which
  // (unlike the order of `named_subt`) does not depend on the string table.
  std::vector<std::pair<const std::string *, const irept *>> named_subs;
  for(const auto &named_sub : irep.get_named_sub())
  {
    if(
      irept::is_comment(named_sub.first) || named_sub.first == ID_type ||
      (irep.id() == ID_symbol && named_sub.first == ID_identifier) ||
      (irep.id() == ID_constant && named_sub.first == ID_value))
    {
      continue;
    }
    named_subs.emplace_back(&id2string(named_sub.first), &named_sub.second);
  }
  std::sort(
    named_subs.begin(),
    named_subs.end(),
    [](const auto &a, const auto &b) { return *a.first < *b.first; });

  hasher.add(std::uint64_t{named_subs.size()});
  for(const auto &named_sub : named_subs)
  {
    hasher.add(*named_sub.first);
    hash(hasher, *named_sub.second);
  }

  hasher.add(std::uint64_t{irep.get_sub().size()});
  for(const auto &sub : irep.get_sub())
    hash(hasher, sub);
}
} // namespace

std::uint64_t loop_sketch(
  const namespacet &ns,
  const goto_programt &goto_program,
  goto_programt::const_targett backwards_goto)
{
  PRECONDITION(backwards_goto->is_backwards_goto());

  // The loop head is the earliest backwards target.
  std::optional<goto_programt::const_targett> loop_head;
  for(const auto &target : backwards_goto->targets)
  {
    if(
      target->location_number <= backwards_goto->location_number &&
      (!loop_head.has_value() ||
       target->location_number < (*loop_head)->location_number))
    {
      loop_head = target;
    }
  }
  CHECK_RETURN(loop_head.has_value());

  constexpr std::size_t components = 16;
  constexpr unsigned bits = 4;
  std::array<std::uint64_t, components> minima;
  minima.fill(std::numeric_limits<std::uint64_t>::max());

  fingerprintt fingerprint{ns};
  std::map<std::uint64_t, std::uint64_t> occurrences;
  for(auto it = *loop_head;; ++it)
  {
    INVARIANT(
      it != goto_program.instructions.end(),
      "loop head must precede the backwards goto");

    const bool ignored =
      it->is_assert() || it->is_assume() || it->is_skip() ||
      it->is_location() ||
      (it->is_goto() && simplify_expr(it->condition(), ns).is_false());
    if(!ignored)
    {
      // An element of the multiset of fingerprints: the n-th occurrence of a
      // fingerprint is an element different from its other occurrences.
      const std::uint64_t f = fingerprint(*it);
      const std::uint64_t element =
        hashert::mix(f ^ hashert::mix(++occurrences[f]));
      for(std::size_t i = 0; i < components; ++i)
      {
        const std::uint64_t value =
          hashert::mix(element + (i + 1) * hashert::golden_ratio);
        minima[i] = std::min(minima[i], value);
      }
    }

    if(it == backwards_goto)
      break;
  }

  std::uint64_t sketch = 0;
  for(std::size_t i = 0; i < components; ++i)
    sketch |= (minima[i] & ((std::uint64_t{1} << bits) - 1)) << (bits * i);
  return sketch;
}

double loop_sketch_similarity(std::uint64_t a, std::uint64_t b)
{
  constexpr std::size_t components = 16;
  constexpr unsigned bits = 4;
  std::size_t equal = 0;
  for(std::size_t i = 0; i < components; ++i)
  {
    const std::uint64_t mask = ((std::uint64_t{1} << bits) - 1) << (bits * i);
    if((a & mask) == (b & mask))
      ++equal;
  }

  // Components of unrelated loops agree with probability 2^-bits.
  const double chance = 1.0 / (1u << bits);
  const double fraction = static_cast<double>(equal) / components;
  return std::max(0.0, (fraction - chance) / (1.0 - chance));
}
