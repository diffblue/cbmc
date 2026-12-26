/*******************************************************************\

Module: Compute dominators for CFG of goto_function

Author: Georg Weissenbacher, georg@weissenbacher.name

\*******************************************************************/

/// \file
/// Compute dominators for CFG of goto_function

#ifndef CPROVER_ANALYSES_CFG_DOMINATORS_H
#define CPROVER_ANALYSES_CFG_DOMINATORS_H

#include <util/sharing_map.h>

#include <goto-programs/cfg.h>
#include <goto-programs/goto_functions.h>
#include <goto-programs/goto_program.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <iosfwd>
#include <set>
#include <type_traits>
#include <utility>
#include <vector>

/// Dominator graph. This computes a control-flow graph (see \ref cfgt) and
/// decorates it with dominator sets per program point, following
/// "A Simple, Fast Dominance Algorithm" by Cooper et al.
/// Templated over the program type (P) and program point type (T), which need
/// to be supported by \ref cfgt. Can compute either dominators or
/// postdominators depending on template parameter `post_dom`.
/// Use \ref cfg_dominators_templatet::dominates to directly query dominance,
/// or \ref cfg_dominators_templatet::get_node to get the \ref cfgt graph node
/// corresponding to a program point, including the in- and out-edges provided
/// by \ref cfgt as well as the dominator set computed by this class.
/// See also https://en.wikipedia.org/wiki/Dominator_(graph_theory)
template <class P, class T, bool post_dom>
class cfg_dominators_templatet
{
public:
  /// Set of program points, backed by a copy-on-write sharing map
  /// (\ref sharing_mapt) so that similar sets share most of their
  /// representation. Explicit per-node `std::set`s need memory quadratic in
  /// the function size: in a straight-line function of N instructions, the
  /// dominator set of instruction i has i + 1 elements, N^2/2 in total. With
  /// sharing, the set of each such instruction is a copy of its predecessor's
  /// set plus one insertion, which copies one root-to-leaf path of the trie.
  /// Straight-line code therefore needs O(N log N) trie nodes in total.
  ///
  /// Unlike `std::set`, this class has no iterators and no defined iteration
  /// order; use \ref for_each to visit the elements.
  class target_sett
  {
  public:
    /// \return True if and only if the set has no elements.
    bool empty() const
    {
      return map.empty();
    }

    /// \return The number of elements in the set.
    std::size_t size() const
    {
      return map.size();
    }

    /// Membership test, with the name and return type of `std::set::count`
    /// so that code written for `std::set` keeps working.
    /// \param t: program point to look up
    /// \return 1 if \p t is in the set, 0 otherwise.
    std::size_t count(const T &t) const
    {
      return map.has_key(t) ? 1 : 0;
    }

    /// Add \p t to the set. Has no effect if \p t is already in the set.
    /// \param t: program point to add
    void insert(const T &t)
    {
      // sharing_mapt::insert requires the key to be absent, so this walks the
      // trie twice (as sharing_mapt::insert_or_replace does).
      if(!map.has_key(t))
        map.insert(t, unitt{});
    }

    /// Invoke \p f on each element of the set. The order is unspecified.
    /// For goto-program targets the elements are ordered by a hash of the
    /// address of the instruction, so the order can differ from one run to
    /// the next (address-space layout randomisation, allocation history).
    /// Callers whose result depends on the order must sort the elements, e.g.
    /// by `location_number`.
    /// \param f: callable taking a `const T &`
    template <typename F>
    void for_each(F &&f) const
    {
      map.iterate([&f](const T &k, const unitt &) { f(k); });
    }

    /// Remove every element that is not in \p other, except \p keep. This is
    /// the intersection step of the dominator fixed point, which always keeps
    /// the program point whose set is being updated.
    ///
    /// The delta view only visits elements in subtrees that are not physically
    /// shared between the two maps. Elements of shared subtrees are in both
    /// sets and are never removed. Intersecting largely overlapping sets (such
    /// as a copy of \p other plus a few insertions) is therefore much cheaper
    /// than an element-wise merge.
    /// \param other: set to intersect with
    /// \param keep: element that is not removed even if \p other does not
    ///   contain it (it is not added if this set does not contain it)
    /// \return True if and only if at least one element was removed.
    bool intersect_with(const target_sett &other, const T &keep)
    {
      typename mapt::delta_viewt delta_view;
      map.get_delta_view(other.map, delta_view, false);

      std::vector<T> to_erase;
      for(const auto &delta_item : delta_view)
      {
        if(!delta_item.is_in_both_maps() && delta_item.k != keep)
          to_erase.push_back(delta_item.k);
      }

      for(const auto &item : to_erase)
        map.erase(item);

      return !to_erase.empty();
    }

  private:
    struct unitt
    {
    };

    struct target_hasht
    {
      /// Program-point hash for integral program points (e.g. Java bytecode
      /// offsets): the value itself.
      template <typename U = T>
      typename std::enable_if<std::is_integral<U>::value, std::size_t>::type
      operator()(const U &t) const
      {
        return std::hash<U>{}(t);
      }

      /// Program-point hash for iterator-like program points (goto-program
      /// targets): the address of the instruction. \ref sharing_mapt
      /// branches on the low-order bits of the hash first, and these bits are
      /// always zero for heap-allocated objects, so they are shifted out.
      /// (Should the alignment assumption not hold, distinct instructions may
      /// share a hash value, which costs time but not correctness.)
      template <typename U = T>
      typename std::enable_if<!std::is_integral<U>::value, std::size_t>::type
      operator()(const U &t) const
      {
        return reinterpret_cast<std::uintptr_t>(&*t) /
               alignof(std::max_align_t);
      }
    };

    typedef sharing_mapt<T, unitt, false, target_hasht> mapt;

    mapt map;
  };

  struct nodet
  {
    target_sett dominators;
  };

  typedef procedure_local_cfg_baset<nodet, P, T> cfgt;
  cfgt cfg;

  void operator()(P &program);

  /// Get the graph node (which gives dominators, predecessors and successors)
  /// for \p program_point
  const typename cfgt::nodet &get_node(const T &program_point) const
  {
    return cfg.get_node(program_point);
  }

  /// Get the graph node (which gives dominators, predecessors and successors)
  /// for \p program_point
  typename cfgt::nodet &get_node(const T &program_point)
  {
    return cfg.get_node(program_point);
  }

  /// Get the graph node index for \p program_point
  typename cfgt::entryt get_node_index(const T &program_point) const
  {
    return cfg.get_node_index(program_point);
  }

  /// Returns true if the program point corresponding to \p rhs_node is
  /// dominated by program point \p lhs. Saves node lookup compared to the
  /// dominates overload that takes two program points, so this version is
  /// preferable if you intend to check more than one potential dominator.
  /// Note by definition all program points dominate themselves.
  bool dominates(T lhs, const nodet &rhs_node) const
  {
    return rhs_node.dominators.count(lhs);
  }

  /// Returns true if program point \p lhs dominates \p rhs.
  /// Note by definition all program points dominate themselves.
  bool dominates(T lhs, T rhs) const
  {
    return dominates(lhs, get_node(rhs));
  }

  /// Returns true if the program point for \p program_point_node is reachable
  /// from the entry point. Saves a lookup compared to the overload taking a
  /// program point, so use this overload if you already have the node.
  bool program_point_reachable(const nodet &program_point_node) const
  {
    // Dominator analysis walks from the entry point, so a side-effect is to
    // identify unreachable program points (those which don't dominate even
    // themselves).
    return !program_point_node.dominators.empty();
  }

  /// Returns true if the program point for \p program_point_node is reachable
  /// from the entry point. Saves a lookup compared to the overload taking a
  /// program point, so use this overload if you already have the node.
  bool program_point_reachable(T program_point) const
  {
    // Dominator analysis walks from the entry point, so a side-effect is to
    // identify unreachable program points (those which don't dominate even
    // themselves).
    return program_point_reachable(get_node(program_point));
  }

  T entry_node;

  void output(std::ostream &) const;

protected:
  typedef typename cfgt::entryt entryt;

  void initialise(P &program);
  void fixedpoint(P &program);
  std::vector<entryt> reverse_postorder(const std::vector<entryt> &roots) const;
};

/// Print the result of the dominator computation
template <class P, class T, bool post_dom>
std::ostream &operator << (
  std::ostream &out,
  const cfg_dominators_templatet<P, T, post_dom> &cfg_dominators)
{
  cfg_dominators.output(out);
  return out;
}

/// Compute dominators
template <class P, class T, bool post_dom>
void cfg_dominators_templatet<P, T, post_dom>::operator()(P &program)
{
  initialise(program);
  fixedpoint(program);
}

/// Initialises the elements of the fixed point analysis
template <class P, class T, bool post_dom>
void cfg_dominators_templatet<P, T, post_dom>::initialise(P &program)
{
  cfg(program);
}

/// Computes the MOP for the dominator analysis
template <class P, class T, bool post_dom>
void cfg_dominators_templatet<P, T, post_dom>::fixedpoint(P &program)
{
  if(cfgt::nodes_empty(program))
    return;

  if(post_dom)
    entry_node = cfgt::get_last_node(program);
  else
    entry_node = cfgt::get_first_node(program);
  const entryt entry_index = cfg.get_node_index(entry_node);
  cfg[entry_index].dominators.insert(entry_node);

  // The nodes whose sets are known before the fixed point: the entry node and,
  // for post-dominators, any further exit nodes.
  std::vector<entryt> roots{entry_index};

  // A program may have multiple "exit" nodes when self loops or assume(false)
  // instructions are present.
  if(post_dom)
  {
    for(auto &cfg_entry : cfg.entry_map)
    {
      if(cfg_entry.second == entry_index)
        continue;

      typename cfgt::nodet &n_it = cfg[cfg_entry.second];
      if(
        n_it.out.empty() ||
        (n_it.out.size() == 1 && n_it.out.begin()->first == cfg_entry.second))
      {
        n_it.dominators.insert(n_it.PC);
        roots.push_back(cfg_entry.second);
      }
    }
  }

  // The worklist holds the ranks of nodes in a reverse post-order (see
  // reverse_postorder), and the node of the lowest rank is visited first. In
  // an acyclic part of the graph, all predecessors of a node (successors, for
  // post-dominators) are then visited before it, so that its first set is
  // already the intersection of all of theirs. With a first-in, first-out
  // worklist, a node could instead be visited before all of its predecessors
  // had a set, and its set, as well as every set computed from it, would have
  // to be corrected later. Each correction removes elements, so that the
  // corrected sets no longer share their representation, which in a chain of
  // if-then-else statements needed memory quadratic in its length.
  const std::vector<entryt> order = reverse_postorder(roots);
  std::vector<std::size_t> rank(cfg.size(), order.size());
  for(std::size_t r = 0; r < order.size(); ++r)
    rank[order[r]] = r;

  std::set<std::size_t> worklist;
  const auto add_successors = [&](const typename cfgt::nodet &node)
  {
    for(const auto &edge : (post_dom ? node.in : node.out))
    {
      INVARIANT(
        rank[edge.first] < order.size(),
        "the depth-first search reaches the nodes added to the worklist");
      worklist.insert(rank[edge.first]);
    }
  };

  for(const entryt root : roots)
    add_successors(cfg[root]);

  while(!worklist.empty())
  {
    // get node from worklist
    const entryt current_index = order[*worklist.begin()];
    worklist.erase(worklist.begin());

    bool changed=false;
    typename cfgt::nodet &node = cfg[current_index];
    const T &current = node.PC;
    if(node.dominators.empty())
    {
      // Start from the smallest set of a predecessor, which keeps the set that
      // the intersections below work on small.
      const target_sett *smallest = nullptr;
      for(const auto &edge : (post_dom ? node.out : node.in))
      {
        const target_sett &other = cfg[edge.first].dominators;
        if(
          !other.empty() &&
          (smallest == nullptr || other.size() < smallest->size()))
        {
          smallest = &other;
        }
      }
      if(smallest != nullptr)
      {
        node.dominators = *smallest;
        node.dominators.insert(current);
        changed = true;
      }
    }

    // compute intersection of predecessors
    for(const auto &edge : (post_dom ? node.out : node.in))
    {
      const target_sett &other=cfg[edge.first].dominators;
      if(other.empty())
        continue;

      changed |= node.dominators.intersect_with(other, current);
    }

    if(changed) // fixed point for node reached?
      add_successors(node);
  }
}

/// Order the nodes that a depth-first search reaches from \p roots along the
/// edges in the direction of the analysis (successors for dominators,
/// predecessors for post-dominators) in reverse post-order: each node comes
/// before the nodes that the search finishes before it. Unless an edge closes
/// a cycle, its source comes before its target.
/// \param roots: the nodes to start the search from, in this order
/// \return the node indices of the reached nodes, in reverse post-order
template <class P, class T, bool post_dom>
std::vector<typename cfg_dominators_templatet<P, T, post_dom>::entryt>
cfg_dominators_templatet<P, T, post_dom>::reverse_postorder(
  const std::vector<entryt> &roots) const
{
  std::vector<entryt> postorder;
  postorder.reserve(cfg.size());
  std::vector<bool> visited(cfg.size(), false);
  // The nodes on the path from the root of the search, each with the next
  // of its edges to follow. The search is iterative, as the paths can be as
  // long as the program.
  std::vector<std::pair<entryt, typename cfgt::edgest::const_iterator>> path;

  const auto edges = [this](entryt n) -> const typename cfgt::edgest &
  { return post_dom ? cfg[n].in : cfg[n].out; };

  for(const entryt root : roots)
  {
    if(visited[root])
      continue;
    visited[root] = true;
    path.emplace_back(root, edges(root).begin());

    while(!path.empty())
    {
      const entryt node = path.back().first;
      if(path.back().second == edges(node).end())
      {
        postorder.push_back(node);
        path.pop_back();
        continue;
      }

      const entryt next = path.back().second->first;
      ++path.back().second;
      if(!visited[next])
      {
        visited[next] = true;
        path.emplace_back(next, edges(next).begin());
      }
    }
  }

  return {postorder.rbegin(), postorder.rend()};
}

/// Pretty-print a single node in the dominator tree. Supply a specialisation if
/// operator<< is not sufficient.
/// \param node: node to print
/// \param out: stream to pretty-print it to
template <class T>
void dominators_pretty_print_node(const T &node, std::ostream &out)
{
  out << node;
}

inline void dominators_pretty_print_node(
  const goto_programt::targett& target,
  std::ostream& out)
{
  out << target->code().pretty();
}

/// Print the result of the dominator computation
template <class P, class T, bool post_dom>
void cfg_dominators_templatet<P, T, post_dom>::output(std::ostream &out) const
{
  for(const auto &node : cfg.entries())
  {
    auto n=node.first;

    dominators_pretty_print_node(n, out);
    if(post_dom)
      out << " post-dominated by ";
    else
      out << " dominated by ";

    // Sort by location number (integral program points by value), which,
    // unlike the iteration order of the set or P::target_less_than (which
    // compares addresses), is the same in every run.
    std::vector<T> sorted_dominators;
    cfg[node.second].dominators.for_each([&sorted_dominators](const T &d)
                                         { sorted_dominators.push_back(d); });
    std::sort(
      sorted_dominators.begin(),
      sorted_dominators.end(),
      [](const T &a, const T &b)
      {
        if constexpr(std::is_integral<T>::value)
          return a < b;
        else
          return a->location_number < b->location_number;
      });

    bool first=true;
    for(const auto &d : sorted_dominators)
    {
      if(!first)
        out << ", ";
      first=false;
      dominators_pretty_print_node(d, out);
    }
    out << "\n";
  }
}

typedef cfg_dominators_templatet<
          const goto_programt, goto_programt::const_targett, false>
        cfg_dominatorst;

typedef cfg_dominators_templatet<
          const goto_programt, goto_programt::const_targett, true>
        cfg_post_dominatorst;

template<>
inline void dominators_pretty_print_node(
  const goto_programt::const_targett &node,
  std::ostream &out)
{
  out << node->location_number;
}

#endif // CPROVER_ANALYSES_CFG_DOMINATORS_H
