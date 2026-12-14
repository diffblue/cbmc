/-
Module: `add_sub`, the exponent adjustment

`addSub_exp_enc`: `add(sign_extension(e, n+1), build_constant(2, n+1))` is
`e + 2` for an `n`-bit signed `e`, `n ≥ 2`.
-/

import Floatbv.Proof.AddSubSum

namespace Floatbv

open Flattening

variable (P : PropIface)

theorem addSub_exp_enc {s : P.St} {be : Bv} (n : Nat) (hn : 2 ≤ n)
    (hb : HasBelow.below (P.next s) be) (hl : be.length = n) :
    Encodes P s (add P (signExt be (be.length + 1)) (buildConstant 2 (be.length + 1)) s)
      (fun _ => True)
      (fun σ r => r.length = n + 1 ∧ toInt σ r = toInt σ be + 2) := by
  have hne : be ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  have e1 : (signExt be (be.length + 1)).length = n + 1 := by
    unfold signExt; rw [length_extension _ _ _ (by omega)]; omega
  have e2 : (buildConstant 2 (be.length + 1)).length = n + 1 := by
    rw [length_buildConstant]; omega
  have h := addSub_enc P false (a := signExt be (be.length + 1))
    (b := buildConstant 2 (be.length + 1)) (by rw [e1, e2])
    (below_extension hb _ _) (below_buildConstant _ _ _)
  refine h.mono ?_
  intro σ _ ⟨hlen, hv⟩
  have t1 := toInt_signExt σ be hne (be.length + 1) (by omega)
  have m1 := toInt_emod σ (signExt be (be.length + 1))
  have m2 := toNat_buildConstant_int σ 2 (be.length + 1)
  have r1 := toInt_range σ be hne
  rw [hl] at r1
  simp only [Bool.false_eq_true, ite_false] at hv
  generalize signExt be (be.length + 1) = A at *
  generalize buildConstant 2 (be.length + 1) = B at *
  generalize (Flattening.addSub P A B false s).1 = R at *
  rw [e1] at m1 hv hlen
  rw [hl] at m2
  refine ⟨by rw [hlen], ?_⟩
  have hp : (2 : Int) ^ (n - 1) * 2 = 2 ^ n := by
    rw [← Int.pow_succ]; congr 1; omega
  have hp2 : (2 : Int) ^ n * 2 = 2 ^ (n + 1) := by rw [← Int.pow_succ]
  have hp3 : (2 : Int) ^ 1 ≤ 2 ^ (n - 1) := by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  refine toInt_of_emod σ R n (by rw [hlen]) _ ?_ ?_ ?_
  · rw [hv, ← m1, m2, t1]; exact Int.add_emod _ _ _
  · omega
  · omega

end Floatbv
