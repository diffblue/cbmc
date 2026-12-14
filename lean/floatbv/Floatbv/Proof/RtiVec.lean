/-
Module: The vector loops of `round_to_integral`

`lowMaskLoop` turns the one-hot `unit` into the mask of the bits below it,
`bitsLoop` extracts the `lsb`, `rbit` and `sticky` bits, and `maskedLoop`
clears the masked bits.
-/

import Floatbv.Impl.RoundToIntegral
import Floatbv.Proof.ToInteger

namespace Floatbv

open Flattening

variable (P : PropIface)

theorem below_headD_u {n : Nat} {r : Bv} (h : HasBelow.below n r) :
    (r.headD (Lit.const false)).Below n := by
  cases r with
  | nil => trivial
  | cons x xs => exact (Bv.below_cons.mp h).1

theorem bool_or_nonzero (b : Bool) (c : Nat) :
    (b || decide (c ≠ 0)) = decide (b.toNat + 2 * c ≠ 0) := by
  cases b <;> simp <;> omega

/-- `lowMaskLoop` on a one-hot `unit` yields the mask of the bits below the
bit that is set. -/
theorem lowMaskLoop_enc : ∀ (u : Bv) (s : P.St), HasBelow.below (P.next s) u →
    Encodes P s (lowMaskLoop P u s) (fun _ => True)
      (fun σ r => r.length = u.length ∧
        (∀ x us, u = x :: us → (r.headD (Lit.const false)).eval σ = decide (toNat σ us ≠ 0)) ∧
        (toNat σ u = 0 → toNat σ r = 0) ∧
        (∀ d, toNat σ u = 2 ^ d → d < u.length → toNat σ r = 2 ^ d - 1))
  | [], s, _ => Encodes.pure (Bv.below_nil _) fun σ => ⟨rfl, by simp, by simp, by simp⟩
  | [x], s, _ => Encodes.pure (Bv.below_cons.mpr ⟨trivial, Bv.below_nil _⟩) fun σ => by
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro x' us h
        have : us = [] := by simpa using (List.cons.inj h).2.symm
        subst this; simp
      · intro _; simp
      · intro d _ hd
        have : d = 0 := by simp at hd; exact hd
        subst this; simp
  | x :: y :: rest, s, hb => by
    rw [Bv.below_cons] at hb
    simp only [lowMaskLoop]
    refine Encodes.bind (lowMaskLoop_enc (y :: rest) s hb.2) fun l1 b1 => ?_
    refine Encodes.bind (P.lor_enc (Lit.Below.mono l1 (Bv.below_cons.mp hb.2).1)
      (below_headD_u b1)) fun l2 b2 => ?_
    refine Encodes.pure (Bv.below_cons.mpr ⟨b2, HasBelow.mono l2 b1⟩) ?_
    intro σ e2 ⟨hlen, hhead, hzero, hone⟩
    have hh := hhead y rest rfl
    clear b1 b2 l1 l2
    generalize (P.lor y ((lowMaskLoop P (y :: rest) s).1.headD (Lit.const false))
      (lowMaskLoop P (y :: rest) s).2).1 = t at e2 ⊢
    generalize (lowMaskLoop P (y :: rest) s).1 = r' at *
    have hy : toNat σ (y :: rest) = (y.eval σ).toNat + 2 * toNat σ rest := toNat_cons σ y rest
    have hu : toNat σ (x :: y :: rest) = (x.eval σ).toNat + 2 * toNat σ (y :: rest) :=
      toNat_cons σ x (y :: rest)
    have ht : t.eval σ = decide (toNat σ (y :: rest) ≠ 0) := by
      rw [e2, hh, bool_or_nonzero, hy]
    have hxb := Bool.toNat_le_one (x.eval σ)
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · intro x' us h
      have h2 := (List.cons.inj h).2
      subst h2
      simpa using ht
    · intro h0
      have h1 : toNat σ (y :: rest) = 0 := by omega
      have h2 := hzero h1
      rw [toNat_cons, h2, ht]
      simp [h1]
    · intro d hd hdl
      cases d with
      | zero =>
        have h1 : toNat σ (y :: rest) = 0 := by simp at hd; omega
        have h2 := hzero h1
        rw [toNat_cons, h2, ht]
        simp [h1]
      | succ d' =>
        have hp : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ]; omega
        have h1 : toNat σ (y :: rest) = 2 ^ d' := by rw [hp] at hd; omega
        have h2 := hone d' h1 (by simp at hdl; omega)
        have hpos := two_pow_pos d'
        rw [toNat_cons, h2, ht, h1, hp]
        simp
        omega

/-- The three bit vectors of `bitsLoop`. -/
theorem bitsLoop_enc : ∀ (x u l : Bv) (s : P.St), u.length = x.length → l.length = x.length →
    x ≠ [] → HasBelow.below (P.next s) x → HasBelow.below (P.next s) u →
    HasBelow.below (P.next s) l →
    Encodes P s (bitsLoop P x u l s) (fun _ => True)
      (fun σ r => r.1.length = x.length ∧ r.2.1.length = x.length - 1 ∧
        r.2.2.length = x.length - 1 ∧
        bits σ r.1 = List.zipWith (· && ·) (bits σ x) (bits σ u) ∧
        bits σ r.2.1 = List.zipWith (· && ·) (bits σ x) (bits σ u).tail ∧
        bits σ r.2.2 = List.zipWith (· && ·) (bits σ x) (bits σ l).tail)
  | [], _, _, _, _, _, h, _, _, _ => absurd rfl h
  | [x], [u], l, s, _, hll, _, hx, hu, _ => by
    obtain ⟨l0, rfl⟩ : ∃ l0, l = [l0] := by
      cases l with
      | nil => simp at hll
      | cons a as => cases as with
        | nil => exact ⟨a, rfl⟩
        | cons => simp at hll
    simp only [bitsLoop]
    rw [Bv.below_cons] at hx hu
    refine Encodes.bind (P.land_enc hx.1 hu.1) fun l1 b1 => ?_
    refine Encodes.pure (a := (([_], [], []) : Bv × Bv × Bv))
      ⟨Bv.below_cons.mpr ⟨b1, Bv.below_nil _⟩, Bv.below_nil _, Bv.below_nil _⟩ ?_
    intro σ e
    simp [bits, e]
  | x :: x' :: xs, u :: u' :: us, l :: l' :: ls, s, hlu, hll, _, hx, hu, hl => by
    simp only [bitsLoop]
    have hlu' : (u' :: us).length = (x' :: xs).length := by simpa using hlu
    have hll' : (l' :: ls).length = (x' :: xs).length := by simpa using hll
    rw [Bv.below_cons] at hx hu hl
    have hu1 := (Bv.below_cons.mp hu.2).1
    have hl1 := (Bv.below_cons.mp hl.2).1
    refine Encodes.bind (P.land_enc hx.1 hu.1) fun l1 b1 => ?_
    refine Encodes.bind (P.land_enc (hx.1.mono l1) (hu1.mono l1)) fun l2 b2 => ?_
    refine Encodes.bind (P.land_enc (hx.1.mono (Nat.le_trans l1 l2))
      (hl1.mono (Nat.le_trans l1 l2))) fun l3 b3 => ?_
    have hm : P.next s ≤ P.next (P.land x l' (P.land x u' (P.land x u s).2).2).2 := by omega
    refine Encodes.bind (bitsLoop_enc (x' :: xs) (u' :: us) (l' :: ls) _ hlu' hll'
      (by simp) (HasBelow.mono hm hx.2) (HasBelow.mono hm hu.2) (HasBelow.mono hm hl.2))
      fun l4 b4 => ?_
    refine Encodes.pure (a := (_ :: _, _ :: _, _ :: _) )
      ⟨Bv.below_cons.mpr ⟨b1.mono (by omega), b4.1⟩, Bv.below_cons.mpr
        ⟨b2.mono (by omega), b4.2.1⟩, Bv.below_cons.mpr ⟨b3.mono (by omega), b4.2.2⟩⟩ ?_
    intro σ ⟨h1, h2, h3, h4, h5, h6⟩ e3 e2 e1
    simp only [List.length_cons, h1, h2, h3, bits_cons, h4, h5, h6, e1, e2, e3, List.tail_cons,
      List.zipWith_cons_cons, Nat.add_sub_cancel]
    simp
  | [x], [], _, _, hlu, _, _, _, _, _ => by simp at hlu
  | [x], _ :: _ :: _, _, _, hlu, _, _, _, _, _ => by simp at hlu
  | x :: x' :: xs, [], _, _, hlu, _, _, _, _, _ => by simp at hlu
  | x :: x' :: xs, [_], _, _, hlu, _, _, _, _, _ => by simp at hlu
  | x :: x' :: xs, _ :: _ :: _, [], _, _, hll, _, _, _, _ => by simp at hll
  | x :: x' :: xs, _ :: _ :: _, [_], _, _, hll, _, _, _, _ => by simp at hll

theorem maskedLoop_enc : ∀ (x l : Bv) (s : P.St), l.length = x.length →
    HasBelow.below (P.next s) x → HasBelow.below (P.next s) l →
    Encodes P s (maskedLoop P x l s) (fun _ => True)
      (fun σ r => r.length = x.length ∧
        bits σ r = List.zipWith (fun a b => a && !b) (bits σ x) (bits σ l))
  | [], [], s, _, _, _ => Encodes.pure (Bv.below_nil _) fun σ => ⟨rfl, rfl⟩
  | x :: xs, y :: ys, s, hl, hx, hy => by
    simp only [maskedLoop]
    rw [Bv.below_cons] at hx hy
    refine Encodes.bind (P.land_enc hx.1 (Lit.below_not.mpr hy.1)) fun l1 b1 => ?_
    refine Encodes.bind (maskedLoop_enc xs ys _ (by simpa using hl) (HasBelow.mono l1 hx.2)
      (HasBelow.mono l1 hy.2)) fun l2 b2 => ?_
    refine Encodes.pure (Bv.below_cons.mpr ⟨b1.mono l2, b2⟩) ?_
    intro σ ⟨hlen, hv⟩ e
    simp [hlen, hv, e]
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl

/-! ## Shapes of the vectors -/

theorem val_unitShape (D k : Nat) :
    val (List.replicate D false ++ true :: List.replicate k false) = 2 ^ D := by
  rw [val_append, val_replicate_false]
  simp [val_replicate_false]

theorem val_maskShape (D k : Nat) :
    val (List.replicate D true ++ List.replicate k false) = 2 ^ D - 1 := by
  rw [val_append, val_replicate_false]
  have := val_replicate_true D
  simp at this ⊢
  omega

theorem eq_unitShape (bs : List Bool) (D : Nat) (h : val bs = 2 ^ D) (hD : D < bs.length) :
    bs = List.replicate D false ++ true :: List.replicate (bs.length - D - 1) false := by
  apply val_inj
  · simp; omega
  · rw [val_unitShape]; exact h

theorem eq_maskShape (bs : List Bool) (D : Nat) (h : val bs = 2 ^ D - 1) (hD : D ≤ bs.length) :
    bs = List.replicate D true ++ List.replicate (bs.length - D) false := by
  apply val_inj
  · simp; omega
  · rw [val_maskShape]; exact h

theorem any_zipWith_false : ∀ (bs : List Bool) (k : Nat),
    (List.zipWith (· && ·) bs (List.replicate k false)).any id = false
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | b :: bs, k + 1 => by
    simp [List.replicate_succ, any_zipWith_false bs k]

theorem any_zipWith_unit : ∀ (D k : Nat) (bs : List Bool), D < bs.length →
    (List.zipWith (· && ·) bs (List.replicate D false ++ true :: List.replicate k false)).any id =
      bs.getD D false
  | 0, k, b :: bs, _ => by
    simp only [List.replicate_zero, List.nil_append, List.zipWith_cons_cons, List.any_cons,
      any_zipWith_false bs k]
    simp
  | D + 1, k, b :: bs, h => by
    simp only [List.replicate_succ, List.cons_append, List.zipWith_cons_cons, List.any_cons,
      Bool.and_false, id, Bool.false_or, List.getD_cons_succ]
    exact any_zipWith_unit D k bs (by simpa using h)

theorem any_zipWith_mask : ∀ (j k : Nat) (bs : List Bool),
    (List.zipWith (· && ·) bs (List.replicate j true ++ List.replicate k false)).any id =
      (bs.take j).any id
  | 0, k, bs => by simpa using any_zipWith_false bs k
  | j + 1, k, [] => by simp
  | j + 1, k, b :: bs => by
    simp only [List.replicate_succ, List.cons_append, List.zipWith_cons_cons, List.any_cons,
      List.take_succ_cons, Bool.and_true, any_zipWith_mask j k bs]

theorem zipWith_clear_false : ∀ (bs : List Bool) (k : Nat), bs.length = k →
    List.zipWith (fun a b => a && !b) bs (List.replicate k false) = bs
  | [], 0, _ => rfl
  | b :: bs, k + 1, h => by
    simp only [List.replicate_succ, List.zipWith_cons_cons]
    rw [zipWith_clear_false bs k (by simpa using h)]
    simp
  | [], k + 1, h => by simp at h
  | _ :: _, 0, h => by simp at h

theorem zipWith_mask : ∀ (D k : Nat) (bs : List Bool), bs.length = D + k →
    List.zipWith (fun a b => a && !b) bs (List.replicate D true ++ List.replicate k false) =
      List.replicate D false ++ bs.drop D
  | 0, k, bs, h => by simpa using zipWith_clear_false bs k (by simpa using h)
  | D + 1, k, [], h => by exfalso; have h' : 0 = D + 1 + k := h; omega
  | D + 1, k, b :: bs, h => by
    simp only [List.replicate_succ, List.cons_append, List.zipWith_cons_cons, List.drop_succ_cons]
    rw [zipWith_mask D k bs (by simp at h; omega)]
    simp

theorem getD_eq_testBit : ∀ (D : Nat) (bs : List Bool), D < bs.length →
    bs.getD D false = decide (val bs / 2 ^ D % 2 = 1)
  | 0, b :: bs, _ => by cases b <;> simp [val_cons] <;> omega
  | D + 1, b :: bs, h => by
    simp only [List.getD_cons_succ]
    rw [getD_eq_testBit D bs (by simpa using h)]
    have : val (b :: bs) / 2 ^ (D + 1) = val bs / 2 ^ D := by
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      congr 1
      simp only [val_cons]
      have := Bool.toNat_le_one b
      omega
    rw [this]

theorem val_mask_clear (bs : List Bool) (D : Nat) :
    val (List.replicate D false ++ bs.drop D) = val bs / 2 ^ D * 2 ^ D := by
  rw [val_append, val_replicate_false, val_drop]
  simp [Nat.mul_comm]

end Floatbv
