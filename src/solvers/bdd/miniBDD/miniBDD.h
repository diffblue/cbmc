/*******************************************************************\

Module: A minimalistic BDD library, following Bryant's original paper
        and Andersen's lecture notes

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// A minimalistic BDD library, following Bryant's original paper and Andersen's
///   lecture notes

#ifndef CPROVER_SOLVERS_BDD_MINIBDD_MINIBDD_H
#define CPROVER_SOLVERS_BDD_MINIBDD_MINIBDD_H

/*! \file solvers/bdd/miniBDD/miniBDD.h
 * \brief Small BDD implementation
 *
 * \author Daniel Kroening <kroening@kroening.com>
 * \date   Mon Sep 28 00:00:00 BST 2009
*/

#include <deque>
#include <map>
#include <stack>
#include <string>
#include <unordered_map>
#include <vector>

class mini_bddt
{
public:
  mini_bddt();
  mini_bddt(const mini_bddt &x);
  ~mini_bddt();

  // Boolean operators on BDDs
  mini_bddt operator!() const;
  mini_bddt operator^(const mini_bddt &) const;
  mini_bddt operator==(const mini_bddt &) const;
  mini_bddt operator&(const mini_bddt &)const;
  mini_bddt operator|(const mini_bddt &) const;

  // copy operator
  mini_bddt &operator=(const mini_bddt &);

  bool is_constant() const;
  bool is_true() const;
  bool is_false() const;

  unsigned var() const;
  const mini_bddt &low() const;
  const mini_bddt &high() const;
  unsigned node_number() const;
  void clear();

  bool is_initialized() const
  {
    return node != nullptr;
  }

  // internal
  explicit mini_bddt(class mini_bdd_nodet *_node);
  class mini_bdd_nodet *node;
};

class mini_bdd_nodet
{
public:
  class mini_bdd_mgrt *mgr;
  unsigned var, node_number, reference_counter;
  mini_bddt low, high;

  mini_bdd_nodet(
    class mini_bdd_mgrt *_mgr,
    unsigned _var,
    unsigned _node_number,
    const mini_bddt &_low,
    const mini_bddt &_high);

  void add_reference();
  void remove_reference();
};

class mini_bdd_mgrt
{
public:
  mini_bdd_mgrt();
  ~mini_bdd_mgrt();

  mini_bddt Var(const std::string &label);

  void DumpDot(std::ostream &out, bool supress_zero = false) const;
  void DumpTikZ(
    std::ostream &out,
    bool supress_zero = false,
    bool node_numbers = true) const;
  void DumpTable(std::ostream &out) const;

  const mini_bddt &True() const;
  const mini_bddt &False() const;

  friend class mini_bdd_nodet;

  // create a node (consulting the reverse-map)
  mini_bddt mk(unsigned var, const mini_bddt &low, const mini_bddt &high);

  std::size_t number_of_nodes();

  struct var_table_entryt
  {
    std::string label;
    explicit var_table_entryt(const std::string &_label);
  };

  typedef std::vector<var_table_entryt> var_tablet;
  var_tablet var_table;

protected:
  // Nodes are addressed by pointer from reverse_map, free and mini_bddt, so
  // existing elements must never move: nodes are only ever appended with
  // push_back and never erased (dead nodes are recycled via `free`). This
  // rules out std::vector. std::deque keeps addresses stable under push_back
  // and, with libstdc++ and libc++, allocates nodes in blocks rather than one
  // at a time as std::list does, which improves locality.
  typedef std::deque<mini_bdd_nodet> nodest;
  nodest nodes;
  mini_bddt true_bdd, false_bdd;

  // this is our reverse-map for nodes
  struct reverse_keyt
  {
    unsigned var, low, high;
    reverse_keyt(unsigned _var, const mini_bddt &_low, const mini_bddt &_high);

    // Once we move to C++20 this can become `= default`.
    bool operator==(const reverse_keyt &) const;
  };

  /// Hash of a reverse_keyt, combining var, low and high, so that the unique
  /// table can be a hash table
  struct reverse_key_hasht
  {
    std::size_t operator()(const reverse_keyt &) const;
  };

  typedef std::unordered_map<reverse_keyt, mini_bdd_nodet *, reverse_key_hasht>
    reverse_mapt;
  reverse_mapt reverse_map;

  typedef std::stack<mini_bdd_nodet *> freet;
  freet free;
};

mini_bddt restrict(const mini_bddt &u, unsigned var, const bool value);
mini_bddt exists(const mini_bddt &u, unsigned var);
mini_bddt
substitute(const mini_bddt &where, unsigned var, const mini_bddt &by_what);
std::string cubes(const mini_bddt &u);
bool OneSat(const mini_bddt &v, std::map<unsigned, bool> &assignment);

// inline functions
#include "miniBDD.inc" // IWYU pragma: keep

#endif // CPROVER_SOLVERS_BDD_MINIBDD_MINIBDD_H
