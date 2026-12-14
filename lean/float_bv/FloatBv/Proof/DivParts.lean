/-
Module: the quotient fraction and the exponent of `float_bvt::div`

What the circuit-level (`exprt`-level) division of the padded fractions and the exponent
arithmetic of `div` compute, as numbers.
-/

import FloatBv.Proof.DivNorm

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- The fraction of `div`, before it is forced to zero: the quotient of the padded dividend
fraction by the divisor fraction, with "there is a remainder" as its lowest bit. -/
def divFrac (zq zr : Nat) (n1 f2 : BV) : BV :=
  let fraction1 := BV.concat n1 ⟨n1.w * 2 + 1 - n1.w, 0⟩
  let fraction2 := f2.resize false fraction1.w
  BV.concat (BV.udiv zq fraction1 fraction2)
    (BV.ofBool (decide ((BV.umod zr fraction1 fraction2).v ≠ 0)))

/-- The exponent of `div`. -/
def divExp (e1 e2 : BV) : BV := (e1.sub (e2.resize true e1.w)).add (BV.ofInt e1.w sp.f)

theorem divUnpacked_fraction (zq zr : Nat) (x y : BV) :
    (divUnpacked sp zq zr x y).fraction =
      if (!(unpack sp x).NaN && (unpack sp y).infinity) = true then
        ⟨(divFrac zq zr (divNorm sp x).1 (unpack sp y).fraction).w, 0⟩
      else divFrac zq zr (divNorm sp x).1 (unpack sp y).fraction := rfl

theorem divUnpacked_exponent (zq zr : Nat) (x y : BV) :
    (divUnpacked sp zq zr x y).exponent = divExp sp (divNorm sp x).2 (unpack sp y).exponent := rfl

theorem divFrac_spec (zq zr : Nat) (n1 f2 : BV) (hn1 : n1.w = sp.f + 1)
    (hn1v : n1.v < 2 ^ (sp.f + 1)) (hf2 : f2.w = sp.f + 1) :
    (divFrac zq zr n1 f2).w = 2 * sp.f + 4 ∧ (divFrac zq zr n1 f2).v < 2 ^ (2 * sp.f + 4) ∧
    (f2.v ≠ 0 → (divFrac zq zr n1 f2).v =
      2 * (n1.v * 2 ^ (sp.f + 2) / f2.v) +
        (if n1.v * 2 ^ (sp.f + 2) % f2.v = 0 then 0 else 1)) := by
  have hf := sp.hf
  have hw1 : n1.w * 2 + 1 - n1.w = sp.f + 2 := by omega
  have hA : n1.v * 2 ^ (sp.f + 2) < 2 ^ (2 * sp.f + 3) := by
    calc n1.v * 2 ^ (sp.f + 2) < 2 ^ (sp.f + 1) * 2 ^ (sp.f + 2) :=
          Nat.mul_lt_mul_of_pos_right hn1v (Nat.two_pow_pos _)
      _ = 2 ^ (2 * sp.f + 3) := by rw [← Nat.pow_add]; congr 1; omega
  have hfr1 : BV.concat n1 ⟨n1.w * 2 + 1 - n1.w, 0⟩ = ⟨2 * sp.f + 3, n1.v * 2 ^ (sp.f + 2)⟩ := by
    unfold BV.concat
    simp only [hw1, Nat.add_zero]
    congr 1
    omega
  have hfr2 : f2.resize false (2 * sp.f + 3) = ⟨2 * sp.f + 3, f2.v⟩ := by
    unfold BV.resize
    have hn : ¬ 2 * sp.f + 3 ≤ f2.w := by omega
    simp only [hn, ite_false, Bool.false_and, Bool.false_eq_true]
  unfold divFrac
  simp only [hfr1, hfr2]
  by_cases hz : f2.v = 0
  · have e1 : BV.udiv zq ⟨2 * sp.f + 3, n1.v * 2 ^ (sp.f + 2)⟩ ⟨2 * sp.f + 3, f2.v⟩ =
        ⟨2 * sp.f + 3, zq % 2 ^ (2 * sp.f + 3)⟩ := by unfold BV.udiv; simp [hz]
    simp only [e1]
    unfold BV.concat BV.ofBool
    refine ⟨by show 2 * sp.f + 3 + 1 = 2 * sp.f + 4; omega, ?_, fun h => absurd hz h⟩
    simp only []
    have hzq : zq % 2 ^ (2 * sp.f + 3) < 2 ^ (2 * sp.f + 3) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hb1 : ∀ b : Bool, b.toNat ≤ 1 := by intro b; cases b <;> simp
    have hb := hb1 (decide ((BV.umod zr ⟨2 * sp.f + 3, n1.v * 2 ^ (sp.f + 2)⟩
      ⟨2 * sp.f + 3, f2.v⟩).v ≠ 0))
    have : 2 ^ (2 * sp.f + 4) = 2 * 2 ^ (2 * sp.f + 3) := Nat.pow_succ'
    show _ * 2 ^ 1 + _ < _
    omega
  · have e1 : BV.udiv zq ⟨2 * sp.f + 3, n1.v * 2 ^ (sp.f + 2)⟩ ⟨2 * sp.f + 3, f2.v⟩ =
        ⟨2 * sp.f + 3, n1.v * 2 ^ (sp.f + 2) / f2.v⟩ := by unfold BV.udiv; simp [hz]
    have e2 : BV.umod zr ⟨2 * sp.f + 3, n1.v * 2 ^ (sp.f + 2)⟩ ⟨2 * sp.f + 3, f2.v⟩ =
        ⟨2 * sp.f + 3, n1.v * 2 ^ (sp.f + 2) % f2.v⟩ := by unfold BV.umod; simp [hz]
    simp only [e1, e2]
    unfold BV.concat BV.ofBool
    have hq : n1.v * 2 ^ (sp.f + 2) / f2.v < 2 ^ (2 * sp.f + 3) :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hA
    have hb : ∀ r : Nat, (decide (r ≠ 0)).toNat = if r = 0 then 0 else 1 := by
      intro r; by_cases h : r = 0 <;> simp [h]
    have : 2 ^ (2 * sp.f + 4) = 2 * 2 ^ (2 * sp.f + 3) := Nat.pow_succ'
    refine ⟨by show 2 * sp.f + 3 + 1 = 2 * sp.f + 4; omega, ?_, fun _ => ?_⟩
    · show _ * 2 ^ 1 + _ < _
      simp only [hb]
      split <;> omega
    · show _ * 2 ^ 1 + _ = _
      simp only [hb]
      omega

theorem divExp_wf (e1 e2 : BV) : (divExp sp e1 e2).Wf := by
  unfold divExp BV.Wf BV.add; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem divExp_w (e1 e2 : BV) : (divExp sp e1 e2).w = e1.w := rfl

/-- The exponent of the quotient, when nothing wraps. -/
theorem divExp_toInt (e1 e2 : BV) (k : Nat) (h1 : e1.w = k + 1) (h2 : e2.w ≤ k + 1)
    (h2' : 1 ≤ e2.w) (w2 : e2.Wf)
    (hlo : -(2 ^ k : Int) ≤ e1.toInt - e2.toInt) (hhi : e1.toInt - e2.toInt < 2 ^ k)
    (hf : (sp.f : Int) < 2 ^ k)
    (hlo' : -(2 ^ k : Int) ≤ e1.toInt - e2.toInt + sp.f)
    (hhi' : e1.toInt - e2.toInt + sp.f < 2 ^ k) :
    (divExp sp e1 e2).toInt = e1.toInt - e2.toInt + sp.f := by
  obtain ⟨r1, r2, r3⟩ := resize_toInt e2 e1.w h2' (by omega) w2
  obtain ⟨s1, s2⟩ := toInt_sub' k e1 (e2.resize true e1.w) h1 (e1.toInt - e2.toInt)
    (by rw [r1]) r2 r3 hlo hhi
  have hw : (e1.sub (e2.resize true e1.w)).w = k + 1 := by rw [s2]; exact h1
  have hf0 : -(2 ^ k : Int) ≤ sp.f := by
    have : (0 : Int) ≤ 2 ^ k := by exact_mod_cast Nat.zero_le (2 ^ k)
    omega
  have hone : (BV.ofInt (k + 1) sp.f).toInt = sp.f := toInt_ofInt k sp.f hf0 hf
  have hfw : (BV.ofInt e1.w sp.f) = BV.ofInt (k + 1) sp.f := by rw [h1]
  unfold divExp
  rw [hfw]
  exact (toInt_add k (e1.sub (e2.resize true e1.w)) (BV.ofInt (k + 1) sp.f) hw
    (e1.toInt - e2.toInt + sp.f) (by rw [s1, hone]) (by rw [hw]; rfl) hlo' hhi').1

end FloatBv
