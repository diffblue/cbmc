/-
Module: `add_sub`, the flags and the sign

`addSub_flags_enc`: the NaN and infinity flags, and the sign of the result,
as functions of the operands' flags and signs, the fraction and the sign of
the subtraction.
-/

import Floatbv.Proof.AddSubExp

namespace Floatbv

open Flattening

variable (P : PropIface) (mb : ModeBits)

/-- The NaN flag of `add_sub`. -/
def addSubNaN (i1 i2 n1 n2 s1 s2 : Bool) : Bool :=
  ((i1 && i2) && xor s1 s2) || (n1 || n2)

theorem addSub_flags_enc {s : P.St} {u1 u2 : UFloat} {s2b fsign : Lit} {fr ex : Bv}
    (hmb : mb.Below (P.next s)) (hu1 : HasBelow.below (P.next s) u1)
    (hu2 : HasBelow.below (P.next s) u2) (hs2b : s2b.Below (P.next s))
    (hfs : fsign.Below (P.next s)) (hfr : HasBelow.below (P.next s) fr)
    (hex : HasBelow.below (P.next s) ex) :
    Encodes P s (addSubFlags P mb u1 u2 s2b fsign fr ex s) (fun _ => True)
      (fun σ r =>
        r.NaN.eval σ = addSubNaN (u1.infinity.eval σ) (u2.infinity.eval σ) (u1.NaN.eval σ)
          (u2.NaN.eval σ) (u1.sign.eval σ) (u2.sign.eval σ) ∧
        r.infinity.eval σ = (!r.NaN.eval σ && (u1.infinity.eval σ || u2.infinity.eval σ)) ∧
        (r.infinity.eval σ = true →
          r.sign.eval σ = if u1.infinity.eval σ then u1.sign.eval σ else u2.sign.eval σ) ∧
        (r.NaN.eval σ = false → r.infinity.eval σ = false →
          r.sign.eval σ = if fr.any (Lit.eval σ) = false then
              (if mb.minusInf.eval σ then (u1.sign.eval σ || u2.sign.eval σ)
                else (u1.sign.eval σ && u2.sign.eval σ))
            else xor (if s2b.eval σ then u2.sign.eval σ else u1.sign.eval σ) (fsign.eval σ)) ∧
        r.fraction = fr ∧ r.exponent = ex) := by
  obtain ⟨hmb1, hmb2, hmb3, hmb4, hmb5⟩ := hmb
  obtain ⟨hs1, hi1, hz1, hn1, -, -⟩ := hu1
  obtain ⟨hs2, hi2, hz2, hn2, -, -⟩ := hu2
  unfold addSubFlags
  simp only []
  have M := fun {a : Lit} {n m : Nat} (h : a.Below n) (hh : n ≤ m) => Lit.Below.mono hh h
  refine Encodes.bind (P.land_enc hi1 hi2) fun l1 b1 => ?_
  refine Encodes.bind (P.lxor_enc (M hs1 (by omega)) (M hs2 (by omega))) fun l2 b2 => ?_
  refine Encodes.bind (P.land_enc (M b1 (by omega)) b2) fun l3 b3 => ?_
  refine Encodes.bind (P.lor_enc (M hn1 (by omega)) (M hn2 (by omega))) fun l4 b4 => ?_
  refine Encodes.bind (P.lor_enc (M b3 (by omega)) b4) fun l5 b5 => ?_
  refine Encodes.bind (P.lor_enc (M hi1 (by omega)) (M hi2 (by omega))) fun l6 b6 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (M b5 (by omega))) b6) fun l7 b7 => ?_
  refine Encodes.bind (P.lor_enc b7 (M b5 (by omega))) fun l8 b8 => ?_
  refine Encodes.bind (P.lorL_enc (Bv.below_mono (by omega) hfr)) fun l9 b9 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (M b8 (by omega))) (Lit.below_not.mpr b9))
    fun l10 b10 => ?_
  refine Encodes.bind (P.lselect_enc (M hs2b (by omega)) (M hs2 (by omega)) (M hs1 (by omega)))
    fun l11 b11 => ?_
  refine Encodes.bind (P.lxor_enc b11 (M hfs (by omega))) fun l12 b12 => ?_
  refine Encodes.bind (P.lselect_enc (M hi1 (by omega)) (M hs1 (by omega)) (M hs2 (by omega)))
    fun l13 b13 => ?_
  refine Encodes.bind (P.lor_enc (M hs1 (by omega)) (M hs2 (by omega))) fun l14 b14 => ?_
  refine Encodes.bind (P.land_enc (M hs1 (by omega)) (M hs2 (by omega))) fun l15 b15 => ?_
  refine Encodes.bind (P.lselect_enc (M hmb4 (by omega)) (M b14 (by omega)) b15) fun l16 b16 => ?_
  refine Encodes.bind (P.lselect_enc (M b10 (by omega)) b16 (M b12 (by omega))) fun l17 b17 => ?_
  refine Encodes.bind (P.lselect_enc (M b7 (by omega)) (M b13 (by omega)) b17) fun l18 b18 => ?_
  refine Encodes.pure ⟨b18, M b7 (by omega), M b10 (by omega), M b5 (by omega),
    Bv.below_mono (by omega) hfr, Bv.below_mono (by omega) hex⟩ ?_
  intro σ e18 e17 e16 e15 e14 e13 e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18,
    Lit.eval_not, addSubNaN]
  generalize Lit.eval σ u1.infinity = i1
  generalize Lit.eval σ u2.infinity = i2
  generalize Lit.eval σ u1.sign = a1
  generalize Lit.eval σ u2.sign = a2
  generalize Lit.eval σ u1.NaN = n1
  generalize Lit.eval σ u2.NaN = n2
  generalize Lit.eval σ mb.minusInf = mm
  generalize Lit.eval σ s2b = sb
  generalize Lit.eval σ fsign = fs
  generalize List.any fr (Lit.eval σ) = an
  refine ⟨trivial, trivial, ?_, ?_, trivial, trivial⟩ <;>
  revert i1 i2 a1 a2 n1 n2 mm sb fs an <;> decide

end Floatbv
