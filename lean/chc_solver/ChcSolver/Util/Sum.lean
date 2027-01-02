/-
Module: Sums over a finite list, and counting

Replacements for the `Finset` sums this development would otherwise want from
Mathlib (hw-cbmc's `doc/LEAN-FOR-EBMC.md` §8).  Used only by the termination
measure of the obligation queue.
-/

set_option autoImplicit false

namespace ChcSolver

attribute [local instance] Classical.propDecidable

variable {α : Type}

/-- `Σ_{a ∈ l} f a`.  Duplicates in `l` count more than once, which is
harmless for a measure. -/
def sumOver (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + sumOver f l

@[simp] theorem sumOver_nil (f : α → Nat) : sumOver f [] = 0 := rfl

@[simp] theorem sumOver_cons (f : α → Nat) (a : α) (l : List α) :
    sumOver f (a :: l) = f a + sumOver f l := rfl

theorem sumOver_le {f g : α → Nat} (h : ∀ a, f a ≤ g a) :
    ∀ l : List α, sumOver f l ≤ sumOver g l := by
  intro l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih => exact Nat.add_le_add (h a) ih

/-- One strictly smaller summand at an element that occurs in the list, the
rest no larger: the sum strictly decreases. -/
theorem sumOver_lt {f g : α → Nat} (h : ∀ a, f a ≤ g a) {a₀ : α}
    (hlt : f a₀ < g a₀) : ∀ {l : List α}, a₀ ∈ l → sumOver f l < sumOver g l := by
  intro l hmem
  induction l with
  | nil => exact absurd hmem (by simp)
  | cons a l ih =>
    rcases List.mem_cons.1 hmem with heq | hrest
    · subst heq
      have := sumOver_le h l
      simp only [sumOver_cons]
      omega
    · have := ih hrest
      have := h a
      simp only [sumOver_cons]
      omega

theorem le_sumOver {f : α → Nat} {a₀ : α} :
    ∀ {l : List α}, a₀ ∈ l → f a₀ ≤ sumOver f l := by
  intro l hmem
  induction l with
  | nil => exact absurd hmem (by simp)
  | cons a l ih =>
    rcases List.mem_cons.1 hmem with heq | hrest
    · subst heq; simp only [sumOver_cons]; omega
    · have := ih hrest; simp only [sumOver_cons]; omega

theorem sumOver_append (f : α → Nat) (l₁ l₂ : List α) :
    sumOver f (l₁ ++ l₂) = sumOver f l₁ + sumOver f l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, sumOver_cons, ih]; omega

/-- Number of occurrences of `a` in `l`.  Models `count_frame`
(`std::count_if`, `src/cprover/inductiveness.cpp:99-104`).  Hand-rolled rather
than `List.count` so that no `BEq`/`LawfulBEq` plumbing is needed: formula and
frame equality is classical here. -/
noncomputable def cnt (a : α) : List α → Nat
  | [] => 0
  | b :: l => (if b = a then 1 else 0) + cnt a l

@[simp] theorem cnt_nil (a : α) : cnt a [] = 0 := rfl

theorem cnt_append (a : α) (l₁ l₂ : List α) :
    cnt a (l₁ ++ l₂) = cnt a l₁ + cnt a l₂ := by
  induction l₁ with
  | nil => simp [cnt]
  | cons b l ih => simp only [List.cons_append, cnt, ih]; omega

theorem cnt_singleton_self (a : α) : cnt a [a] = 1 := by simp [cnt]

theorem cnt_singleton_other {a b : α} (h : b ≠ a) : cnt a [b] = 0 := by
  simp [cnt, h]

end ChcSolver
