/-
Module: The shifts of the rounder

`normStages_enc`, `normalizationShift_enc`: `normalization_shift` shifts
the fraction left by the number of leading zeros and subtracts that from the
exponent; the top bit of a non-zero fraction is set afterwards.

`stickyRightShift_enc`: `sticky_right_shift` is the floor of the shift, and
the sticky bit says whether a set bit was lost.

`denormalizationShift_enc`: `denormalization_shift` shifts a fraction whose
exponent is below `1 - bias` right (with sticky bit in bit 0) and sets the
exponent to `-bias`.
-/

import Flattening
import Floatbv.Impl.Rounder
import Floatbv.Proof.RoundMath

namespace Floatbv

open Flattening

variable (P : PropIface)

/-! ## Helpers -/

/-- A two's-complement value is determined by its range and its residue. -/
theorem toInt_eq_of_emod (σ : Asg) (r : Bv) (y : Int) (hr : r ≠ [])
    (hlo : -(2 : Int) ^ (r.length - 1) ≤ y) (hhi : y < (2 : Int) ^ (r.length - 1))
    (hm : y % (2 : Int) ^ r.length = (toNat σ r : Int)) : toInt σ r = y := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil hr
  have h1 : toInt σ (L ++ [m]) = sval (bits σ L ++ [m.eval σ]) := by simp [toInt]
  rw [h1]
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hlo hhi hm
  have h2 : toNat σ (L ++ [m]) = val (bits σ L ++ [m.eval σ]) := by simp [toNat]
  rw [h2] at hm
  apply sval_unique
  · simpa using hm
  · simpa using hlo
  · simpa using hhi

theorem two_pow_int_pos (n : Nat) : (0 : Int) < 2 ^ n := by
  exact_mod_cast Nat.two_pow_pos n

/-- The value of a vector modulo `2^n` is its two's-complement value modulo
`2^n`. -/
theorem toNat_emod_toInt (σ : Asg) (bv : Bv) :
    (toNat σ bv : Int) = toInt σ bv % (2 : Int) ^ bv.length := (toInt_emod σ bv).symm

/-- The two's-complement value of a vector is in range. -/
theorem toInt_range (σ : Asg) (bv : Bv) (h : bv ≠ []) :
    -(2 : Int) ^ (bv.length - 1) ≤ toInt σ bv ∧ toInt σ bv < (2 : Int) ^ (bv.length - 1) := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil h
  have h1 : toInt σ (L ++ [m]) = sval (bits σ L ++ [m.eval σ]) := by simp [toInt]
  have := sval_range (bits σ L) (m.eval σ)
  rw [h1]
  simpa using this

theorem below_take' {n : Nat} {a : Bv} (h : HasBelow.below n a) (k : Nat) :
    HasBelow.below n (a.take k) := fun l hl => h l (List.mem_of_mem_take hl)

theorem below_drop' {n : Nat} {a : Bv} (h : HasBelow.below n a) (k : Nat) :
    HasBelow.below n (a.drop k) := fun l hl => h l (List.mem_of_mem_drop hl)

theorem below_zeros (n k : Nat) : HasBelow.below n (zeros k) := by
  intro l hl
  simp only [zeros, List.mem_replicate] at hl
  rw [hl.2]; trivial

theorem below_replicate {n : Nat} {l : Lit} (h : l.Below n) (k : Nat) :
    HasBelow.below n (List.replicate k l) := by
  intro x hx
  rw [(List.mem_replicate.mp hx).2]; exact h

theorem below_signBit {n : Nat} {a : Bv} (h : HasBelow.below n a) : (signBit a).Below n := by
  simp only [signBit, List.getLastD_eq_getLast?]
  cases hs : a.getLast? with
  | none => trivial
  | some x => exact h x (List.mem_of_getLast? hs)

/-! ## `normalization_shift` -/

theorem norm_step_true (n D v : Nat) (hD : D ≤ n) (hv : v < 2 ^ (n - D)) :
    v * 2 ^ D % 2 ^ n = v * 2 ^ D := by
  apply Nat.mod_eq_of_lt
  have : 2 ^ n = 2 ^ (n - D) * 2 ^ D := by rw [← Nat.pow_add]; congr 1; omega
  rw [this]
  exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos D)

theorem norm_inv_true (n D v : Nat) (hD1 : 1 ≤ D)
    (H : 2 ^ (n - 1) ≤ v * 2 ^ (2 * D - 1)) : 2 ^ (n - 1) ≤ v * 2 ^ D * 2 ^ (D - 1) := by
  rw [Nat.mul_assoc, ← Nat.pow_add]
  rwa [show D + (D - 1) = 2 * D - 1 by omega]

theorem norm_inv_false (n D v : Nat) (hD1 : 1 ≤ D) (hDn : D ≤ n) (hv : 2 ^ (n - D) ≤ v) :
    2 ^ (n - 1) ≤ v * 2 ^ (D - 1) := by
  have : 2 ^ (n - 1) = 2 ^ (n - D) * 2 ^ (D - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [this]
  exact Nat.mul_le_mul_right _ hv

/-- The stages of `normalization_shift`: the fraction is shifted left by
the number the `prefix_is_zero` literals spell, and, if the fraction can be
normalised in `2^d - 1` shifts, its top bit is set. -/
theorem normStages_enc : ∀ (d : Nat) (fr : Bv) (s : P.St), HasBelow.below (P.next s) fr →
    (d = 0 ∨ 2 ^ (d - 1) ≤ fr.length) →
    Encodes P s (normStages P d fr s) (fun _ => True)
      (fun σ out => out.1.length = fr.length ∧ out.2.length = d ∧
        toNat σ out.1 = toNat σ fr * 2 ^ toNat σ out.2.reverse ∧
        (2 ^ (fr.length - 1) ≤ toNat σ fr * 2 ^ (2 ^ d - 1) →
          2 ^ (fr.length - 1) ≤ toNat σ out.1))
  | 0, fr, s, hfr, _ => Encodes.pure (a := ((fr, []) : Bv × List Lit))
      ⟨hfr, HasBelow.list_nil _⟩ fun σ => by simp
  | d + 1, fr, s, hfr, hd => by
    have hn : 2 ^ d ≤ fr.length := by
      rcases hd with h | h
      · omega
      · simpa using h
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    simp only [normStages]
    have hmsb : HasBelow.below (P.next s) (extractMsb fr (2 ^ d)) := below_drop' hfr _
    refine Encodes.bind (isZero_enc P hmsb) fun l1 b1 => ?_
    have hfr1 := Bv.below_mono l1 hfr
    have hsh := below_shiftConst (n := P.next _) .left (2 ^ d) hfr1
    refine Encodes.bind (select_enc P _ _ _ _ (by simp [length_shiftConst]) b1 hsh hfr1)
      fun l2 b2 => ?_
    have hlen : (select P (isZero P (extractMsb fr (2 ^ d)) s).1 (shiftConst fr .left (2 ^ d)) fr
        (isZero P (extractMsb fr (2 ^ d)) s).2).1.length = fr.length := by
      rw [select_length P _ _ _ _ (by simp [length_shiftConst])]; simp [length_shiftConst]
    have hih := normStages_enc d _ _ b2 (by
      rw [hlen]
      exact Or.inr (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1)) hn))
    refine hih.post ⟨hih.below.1, HasBelow.list_cons.mpr ⟨?_, hih.below.2⟩⟩ ?_
    · exact Lit.Below.mono (Nat.le_trans l2 hih.next_le) b1
    intro σ _ ⟨hlen', hlen2, hval, hinv⟩ ⟨hl2, hv2⟩ hz
    rw [toNat_extractMsb] at hz
    have hv := select_toNat hv2
    rw [shiftConst_left_toNat] at hv
    simp only [List.length_cons, List.reverse_cons, hlen2, toNat_concat,
      List.length_reverse]
    generalize (isZero P (extractMsb fr (2 ^ d)) s).1 = z at *
    generalize (select P z (shiftConst fr .left (2 ^ d)) fr
      (isZero P (extractMsb fr (2 ^ d)) s).2).1 = rsel at *
    generalize (normStages P d rsel _).1 = fin at *
    rw [hlen] at hlen' hinv
    refine ⟨hlen', trivial, ?_⟩
    rw [hpow]
    have hdz : (Lit.eval σ z = true) ↔ toNat σ fr < 2 ^ (fr.length - 2 ^ d) := by
      rw [hz, decide_eq_true_eq, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    cases hzv : Lit.eval σ z with
    | true =>
      have hlt := hdz.mp hzv
      rw [hzv] at hv
      simp only [ite_true] at hv
      rw [norm_step_true _ _ _ hn hlt] at hv
      refine ⟨?_, fun H => hinv ?_⟩
      · rw [hval, hv, Nat.mul_assoc, ← Nat.pow_add]; simp [Nat.add_comm]
      · rw [hv]; exact norm_inv_true _ _ _ hpos H
    | false =>
      have hge : 2 ^ (fr.length - 2 ^ d) ≤ toNat σ fr := by
        by_cases h : toNat σ fr < 2 ^ (fr.length - 2 ^ d)
        · have := hdz.mpr h; rw [hzv] at this; simp at this
        · omega
      rw [hzv] at hv
      simp only [Bool.false_eq_true, ite_false] at hv
      refine ⟨?_, fun _ => hinv ?_⟩
      · rw [hval, hv]; simp
      · rw [hv]; exact norm_inv_false _ _ _ hpos hn hge

/-! ## `normalization_shift` -/

theorem addressBits_pos (n : Nat) : 1 ≤ addressBits n := by
  unfold addressBits; split <;> omega

theorem addressBits_ge (n : Nat) : n ≤ 2 ^ addressBits n := by
  unfold addressBits
  split
  · have : 2 ^ 1 = 2 := rfl
    have h1 : 2 ^ 1 ≤ 2 ^ 1 := Nat.le_refl _
    omega
  · rename_i h
    have h1 := @Nat.lt_log2_self (n - 1)
    omega

theorem addressBits_le (n : Nat) (hn : 1 ≤ n) : 2 ^ (addressBits n - 1) ≤ n := by
  unfold addressBits
  split
  · simp
    omega
  · rename_i h
    have h1 := Nat.log2_self_le (n := n - 1) (by omega)
    simp only [Nat.add_sub_cancel]
    omega

theorem length_extension (bv : Bv) (n : Nat) (rep : Rep) (h : bv.length ≤ n) :
    (extension bv n rep).length = n := by
  simp only [extension, List.length_append, List.length_take, List.length_replicate]
  omega

theorem emod_congr_sub (x x' δ M : Int) (h : x % M = x' % M) : (x - δ) % M = (x' - δ) % M := by
  rw [Int.sub_emod, h, ← Int.sub_emod]

theorem below_extension {n : Nat} {a : Bv} (h : HasBelow.below n a) (k : Nat) (rep : Rep) :
    HasBelow.below n (extension a k rep) := by
  unfold extension
  refine Bv.below_append.mpr ⟨below_take' h _, ?_⟩
  apply below_replicate
  split
  · exact below_signBit h
  · trivial

theorem toInt_signExt (σ : Asg) (ex : Bv) (hne : ex ≠ []) (n : Nat) (h : ex.length ≤ n) :
    toInt σ (signExt ex n) = toInt σ ex := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil hne
  exact toInt_signExtension σ L m n (by simpa using h)

theorem normStages_length : ∀ (d : Nat) (fr : Bv) (s : P.St),
    (normStages P d fr s).1.1.length = fr.length ∧ (normStages P d fr s).1.2.length = d
  | 0, fr, s => by simp [normStages]
  | d + 1, fr, s => by
    simp only [normStages, List.length_cons]
    have h := normStages_length d (select P (isZero P (extractMsb fr (2 ^ d)) s).1
      (shiftConst fr .left (2 ^ d)) fr (isZero P (extractMsb fr (2 ^ d)) s).2).1
      (select P (isZero P (extractMsb fr (2 ^ d)) s).1
      (shiftConst fr .left (2 ^ d)) fr (isZero P (extractMsb fr (2 ^ d)) s).2).2
    rw [select_length P _ _ _ _ (by simp [length_shiftConst])] at h
    simp only [length_shiftConst] at h
    exact ⟨h.1, by rw [h.2]⟩

/-- `normalization_shift`. -/
theorem normalizationShift_enc {s : P.St} {fr ex : Bv} (hfr : HasBelow.below (P.next s) fr)
    (hex : HasBelow.below (P.next s) ex) (hfr0 : fr ≠ []) (hex0 : ex ≠ []) :
    Encodes P s (normalizationShift P fr ex s) (fun _ => True)
      (fun σ out => out.1.length = fr.length ∧
        out.2.length = max (addressBits fr.length) (ex.length + 1) ∧
        ∃ δ : Nat, toNat σ out.1 = toNat σ fr * 2 ^ δ ∧
          (toNat σ fr ≠ 0 → 2 ^ (fr.length - 1) ≤ toNat σ out.1 ∧
            (-(2 : Int) ^ (max (addressBits fr.length) (ex.length + 1) - 1) ≤
                toInt σ ex - ((fr.length : Int) - 1) →
              toInt σ out.2 = toInt σ ex - δ))) := by
  have hn1 : 1 ≤ fr.length := by
    cases fr with
    | nil => exact absurd rfl hfr0
    | cons _ _ => simp
  have hge := addressBits_ge fr.length
  have hle := addressBits_le fr.length hn1
  have hpos := addressBits_pos fr.length
  unfold normalizationShift
  simp only []
  rw [ite_neg' (show ¬ (fr.length < 2 ^ (addressBits fr.length - 1)) by omega)]
  have hL : (signExt ex (max (addressBits fr.length) (ex.length + 1))).length =
      max (addressBits fr.length) (ex.length + 1) :=
    length_extension _ _ _ (by omega)
  have hex1 := below_extension hex (max (addressBits fr.length) (ex.length + 1)) .signed
  refine Encodes.bind (normStages_enc P _ fr s hfr (Or.inr hle)) fun l1 b1 => ?_
  have hlens := normStages_length P (addressBits fr.length) fr s
  have hdl : (( normStages P (addressBits fr.length) fr s).1.2.reverse ++
      zeros ((signExt ex (max (addressBits fr.length) (ex.length + 1))).length -
        addressBits fr.length)).length =
      (signExt ex (max (addressBits fr.length) (ex.length + 1))).length := by
    simp only [List.length_append, List.length_reverse, hlens.2, zeros, List.length_replicate]
    omega
  have hdb : HasBelow.below (P.next (normStages P (addressBits fr.length) fr s).2)
      ((normStages P (addressBits fr.length) fr s).1.2.reverse ++
        zeros ((signExt ex (max (addressBits fr.length) (ex.length + 1))).length -
          addressBits fr.length)) := by
    refine Bv.below_append.mpr ⟨?_, below_zeros _ _⟩
    intro l hl
    exact b1.2 l (List.mem_reverse.mp hl)
  have hsub := addSub_enc P true hdl.symm (Bv.below_mono l1 hex1) hdb
  refine hsub.post ⟨?_, hsub.below⟩ ?_
  · exact Bv.below_mono hsub.next_le b1.1
  intro σ _ ⟨hlen, hmod⟩ ⟨hlf, hll, hval, hinv⟩
  generalize (normStages P (addressBits fr.length) fr s).1.1 = fr' at *
  generalize (normStages P (addressBits fr.length) fr s).1.2 = dl at *
  have hx1 := toInt_signExt σ ex hex0 (max (addressBits fr.length) (ex.length + 1)) (by omega)
  have hxr := toInt_range σ ex hex0
  have hx1m := toInt_emod σ (signExt ex (max (addressBits fr.length) (ex.length + 1)))
  have hx1l := toNat_lt σ (signExt ex (max (addressBits fr.length) (ex.length + 1)))
  generalize signExt ex (max (addressBits fr.length) (ex.length + 1)) = ex1 at *
  dsimp only [sub]
  generalize hed : (addSub P ex1 (dl.reverse ++ zeros (ex1.length - addressBits fr.length)) true
    (normStages P (addressBits fr.length) fr s).2).1 = e at *
  generalize hdelta : toNat σ dl.reverse = δ
  have hdn : toNat σ (dl.reverse ++ zeros (ex1.length - addressBits fr.length)) = δ := by
    rw [toNat_append, toNat_zeros, hdelta]; simp
  rw [hdelta] at hval
  rw [hdn] at hmod
  simp only [ite_true] at hmod
  refine ⟨hlf, hlen.trans hL, δ, hval, fun hv => ?_⟩
  have hv1 : 1 ≤ toNat σ fr := Nat.pos_of_ne_zero hv
  have hnl := toNat_lt σ fr'
  rw [hlf] at hnl
  have htop : 2 ^ (fr.length - 1) ≤ toNat σ fr' := by
    apply hinv
    calc 2 ^ (fr.length - 1) ≤ 2 ^ (2 ^ addressBits fr.length - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ toNat σ fr * 2 ^ (2 ^ addressBits fr.length - 1) :=
          Nat.le_mul_of_pos_left _ hv1
  refine ⟨htop, fun hlo => ?_⟩
  have hδ : δ ≤ fr.length - 1 := by
    have h1 : 2 ^ δ ≤ toNat σ fr' := by rw [hval]; exact Nat.le_mul_of_pos_left _ hv1
    have h2 : 2 ^ δ < 2 ^ fr.length := Nat.lt_of_le_of_lt h1 hnl
    have := (Nat.pow_lt_pow_iff_right (by decide)).mp h2
    omega
  have hpow : (2 : Int) ^ (ex.length - 1) ≤ 2 ^ (max (addressBits fr.length) (ex.length + 1) - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  have hne : e ≠ [] := by
    apply List.ne_nil_of_length_pos; omega
  rw [← hx1]
  apply toInt_eq_of_emod σ e _ hne
  · rw [hlen, hL, hx1]; omega
  · rw [hlen, hL, hx1]; omega
  · have h1 : (toNat σ ex1 : Int) % 2 ^ List.length ex1 = toNat σ ex1 :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx1l)
    have := emod_congr_sub (toInt σ ex1) (toNat σ ex1) δ _ (by rw [hx1m, h1])
    rw [hlen, this, hmod, Int.sub_eq_add_neg]

/-! ## `sticky_right_shift` -/

theorem stageDistance_eq (j : Nat) (h : j < sizeTBits) : stageDistance j = 2 ^ j :=
  Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

theorem mod_pow_add_ne_zero (r a b : Nat) :
    r % 2 ^ (a + b) ≠ 0 ↔ (r % 2 ^ a ≠ 0 ∨ r / 2 ^ a % 2 ^ b ≠ 0) := by
  rw [Nat.pow_add, Nat.mod_mul]
  have hp := Nat.two_pow_pos a
  constructor
  · intro h
    by_cases h1 : r % 2 ^ a = 0
    · right; intro h2; apply h; rw [h1, h2]; simp
    · left; exact h1
  · intro h h0
    have h3 : r % 2 ^ a = 0 ∧ 2 ^ a * (r / 2 ^ a % 2 ^ b) = 0 := by omega
    rcases Nat.mul_eq_zero.mp h3.2 with h4 | h4
    · omega
    · rcases h with h | h
      · exact h h3.1
      · exact h h4

/-- The bits `sticky_right_shift` looks at when it shifts by `d ≥ 1`. -/
theorem toNat_lost (σ : Asg) (r : Bv) (d : Nat) (hd : 1 ≤ d) :
    toNat σ (if d ≤ r.length then extract r 0 (d - 1) else r) = toNat σ r % 2 ^ d := by
  split
  · rw [toNat_extract, show d - 1 + 1 = d by omega]; simp
  · rename_i h
    have := toNat_lt σ r
    rw [Nat.mod_eq_of_lt]
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))

theorem below_lost {n : Nat} {r : Bv} (h : HasBelow.below n r) (d : Nat) :
    HasBelow.below n (if d ≤ r.length then extract r 0 (d - 1) else r) := by
  split
  · exact below_take' h _ |> fun h' => below_drop' h' _
  · exact h

/-- The stages of `sticky_right_shift`. -/
theorem stickyStages_enc : ∀ (ls : List Lit) (j : Nat) (r : Bv) (st : Lit) (s : P.St),
    j + ls.length ≤ sizeTBits → HasBelow.below (P.next s) ls → HasBelow.below (P.next s) r →
    st.Below (P.next s) →
    Encodes P s (stickyStages P ls j r st s) (fun _ => True)
      (fun σ out => out.1.length = r.length ∧
        toNat σ out.1 = toNat σ r / 2 ^ encDistFrom σ ls j ∧
        (out.2.eval σ = true ↔
          (st.eval σ = true ∨ toNat σ r % 2 ^ encDistFrom σ ls j ≠ 0)))
  | [], j, r, st, s, _, _, hr, hst => Encodes.pure (a := ((r, st) : Bv × Lit)) ⟨hr, hst⟩
      fun σ => by simp [encDistFrom, Nat.mod_one]
  | l :: ls, j, r, st, s, hj, hls, hr, hst => by
    rw [HasBelow.list_cons] at hls
    simp only [List.length_cons] at hj
    have hjd : stageDistance j = 2 ^ j := stageDistance_eq j (by omega)
    have hd1 : 1 ≤ stageDistance j := by rw [hjd]; exact Nat.two_pow_pos j
    simp only [stickyStages]
    by_cases hl : l ≠ Lit.const false
    · rw [ite_pos' hl]
      refine Encodes.bind (P.lorL_enc (below_lost hr (stageDistance j))) fun l1 b1 => ?_
      refine Encodes.bind (P.land_enc (Lit.Below.mono l1 hls.1) b1) fun l2 b2 => ?_
      refine Encodes.bind (P.lor_enc b2 (Lit.Below.mono (Nat.le_trans l1 l2) hst)) fun l3 b3 => ?_
      have hsh := below_shiftConst (n := P.next _) .lright (stageDistance j)
        (Bv.below_mono (Nat.le_trans l1 (Nat.le_trans l2 l3)) hr)
      refine Encodes.bind (select_enc P l _ _ _ (by simp [length_shiftConst])
        (Lit.Below.mono (Nat.le_trans l1 (Nat.le_trans l2 l3)) hls.1) hsh
        (Bv.below_mono (Nat.le_trans l1 (Nat.le_trans l2 l3)) hr)) fun l4 b4 => ?_
      refine (stickyStages_enc ls (j + 1) _ _ _ (by omega)
        (Bv.below_mono (Nat.le_trans l1 (Nat.le_trans l2 (Nat.le_trans l3 l4))) hls.2) b4
        (Lit.Below.mono l4 b3)).mono ?_
      intro σ _ ⟨hlen, hv, hs⟩ ⟨hl4, hv4⟩ hor hand hlorL
      rw [length_shiftConst] at hl4
      have hlost := toNat_lost σ r (stageDistance j) hd1
      have hlo : (Lit.eval σ (P.lorL (if stageDistance j ≤ r.length then
          extract r 0 (stageDistance j - 1) else r) s).1 = true) ↔
          toNat σ r % 2 ^ stageDistance j ≠ 0 := by
        rw [hlorL, ← hlost, Ne, toNat_eq_zero_iff]; simp
      have hv4' := select_toNat hv4
      rw [shiftConst_lright_toNat] at hv4'
      refine ⟨hlen.trans hl4, ?_⟩
      simp only [encDistFrom]
      cases hlv : l.eval σ with
      | true =>
        rw [hlv] at hv4' hand
        simp only [ite_true] at hv4'
        rw [hv4'] at hv hs
        simp only [Bool.toNat_true, Nat.one_mul]
        refine ⟨?_, ?_⟩
        · rw [hv, Nat.div_div_eq_div_mul, ← Nat.pow_add]
        · rw [hs, hor, hand, mod_pow_add_ne_zero, ← hlo]
          simp only [Bool.true_and, Bool.or_eq_true]
          constructor
          · rintro ((h | h) | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
      | false =>
        rw [hlv] at hv4' hand
        simp only [Bool.false_eq_true, ite_false] at hv4'
        rw [hv4'] at hv hs
        simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add]
        refine ⟨hv, ?_⟩
        rw [hs, hor, hand]
        simp
    · rw [ite_neg' hl]
      have hl' : l = Lit.const false := Classical.byContradiction hl
      refine (stickyStages_enc ls (j + 1) r st s (by omega) hls.2 hr hst).mono ?_
      intro σ _ ⟨hlen, hv, hs⟩
      refine ⟨hlen, ?_⟩
      simp only [encDistFrom, hl', Lit.eval_const, Bool.toNat_false, Nat.zero_mul, Nat.zero_add]
      exact ⟨hv, hs⟩

theorem stickyStages_length : ∀ (ls : List Lit) (j : Nat) (r : Bv) (st : Lit) (s : P.St),
    (stickyStages P ls j r st s).1.1.length = r.length
  | [], j, r, st, s => rfl
  | l :: ls, j, r, st, s => by
    simp only [stickyStages]
    by_cases hl : l ≠ Lit.const false
    · rw [ite_pos' hl]
      rw [stickyStages_length]
      rw [select_length P _ _ _ _ (by simp [length_shiftConst])]
      simp [length_shiftConst]
    · rw [ite_neg' hl]
      exact stickyStages_length ls (j + 1) r st s

theorem below_headD {n : Nat} {a : Bv} (h : HasBelow.below n a) :
    (a.headD (Lit.const false)).Below n := by
  cases a with
  | nil => trivial
  | cons x xs => exact h x (List.mem_cons_self ..)

/-- `sticky_right_shift`: the floor of the shift, and the sticky bit. -/
theorem stickyRightShift_enc {s : P.St} {op dist : Bv} (hl : dist.length ≤ sizeTBits)
    (hop : HasBelow.below (P.next s) op) (hd : HasBelow.below (P.next s) dist) :
    Encodes P s (stickyRightShift P op dist s) (fun _ => True)
      (fun σ out => out.1.length = op.length ∧
        toNat σ out.1 = toNat σ op / 2 ^ toNat σ dist ∧
        (out.2.eval σ = true ↔ toNat σ op % 2 ^ toNat σ dist ≠ 0)) := by
  unfold stickyRightShift
  refine (stickyStages_enc P dist 0 op (Lit.const false) s (by omega) hd hop trivial).mono ?_
  intro σ _ ⟨hlen, hv, hs⟩
  rw [encDist_eq_toNat σ dist hl] at hv hs
  exact ⟨hlen, hv, by simpa using hs⟩

theorem stickyRightShift_length (op dist : Bv) (s : P.St) :
    (stickyRightShift P op dist s).1.1.length = op.length :=
  stickyStages_length P dist 0 op (Lit.const false) s

/-! ## `denormalization_shift` -/

theorem FSpec.bias_pos (sp : FSpec) : 1 ≤ sp.bias := by
  have h : 2 ^ 1 ≤ 2 ^ (sp.e - 1) := Nat.pow_le_pow_right (by decide) (by have := sp.he; omega)
  unfold FSpec.bias; omega

theorem length_buildConstant (n : Int) (w : Nat) : (buildConstant n w).length = w := by
  simp [buildConstant, length_natBits]

theorem below_buildConstant (m : Nat) (n : Int) (w : Nat) :
    HasBelow.below m (buildConstant n w) := by
  intro l hl
  simp only [buildConstant, List.mem_map] at hl
  obtain ⟨b, _, rfl⟩ := hl
  trivial

theorem toInt_buildConstant (σ : Asg) (n : Int) (w : Nat) (hw : 1 ≤ w)
    (hlo : -(2 : Int) ^ (w - 1) ≤ n) (hhi : n < (2 : Int) ^ (w - 1)) :
    toInt σ (buildConstant n w) = n := by
  have hne : buildConstant n w ≠ [] := by
    apply List.ne_nil_of_length_pos; rw [length_buildConstant]; omega
  apply toInt_eq_of_emod σ _ n hne
  · rw [length_buildConstant]; exact hlo
  · rw [length_buildConstant]; exact hhi
  · rw [length_buildConstant, toNat_buildConstant_int]

theorem select_toInt {σ : Asg} {c : Lit} {a b r : Bv}
    (h : bits σ r = if c.eval σ then bits σ a else bits σ b) :
    toInt σ r = if c.eval σ then toInt σ a else toInt σ b := by
  simp only [toInt, h]; split <;> rfl

/-- The padding of the fraction in `denormalization_shift`. -/
theorem pad_props (sp : FSpec) (σ : Asg) {n : Nat} (fr : Bv) (hfr : HasBelow.below n fr) :
    (if fr.length < sp.f + 3 then concatenate (zeros (sp.f + 3 - fr.length)) fr else fr).length =
      max fr.length (sp.f + 3) ∧
    toNat σ (if fr.length < sp.f + 3 then concatenate (zeros (sp.f + 3 - fr.length)) fr else fr) =
      toNat σ fr * 2 ^ (max fr.length (sp.f + 3) - fr.length) ∧
    HasBelow.below n (if fr.length < sp.f + 3 then concatenate (zeros (sp.f + 3 - fr.length)) fr
      else fr) := by
  by_cases h : fr.length < sp.f + 3
  · rw [ite_pos' h]
    refine ⟨?_, ?_, ?_⟩
    · simp [concatenate, zeros]; omega
    · rw [toNat_concatenate, toNat_zeros, Nat.zero_add]
      simp only [zeros, List.length_replicate]
      rw [Nat.max_eq_right (by omega), Nat.mul_comm]
    · exact Bv.below_append.mpr ⟨below_zeros _ _, hfr⟩
  · rw [ite_neg' h]
    refine ⟨?_, ?_, hfr⟩
    · rw [Nat.max_eq_left (by omega)]
    · rw [Nat.max_eq_left (by omega)]; simp

theorem sign_iff (σ : Asg) (bv : Bv) (hne : bv ≠ []) :
    (signBit bv).eval σ = true ↔ toInt σ bv < 0 := by
  obtain ⟨L, m, rfl⟩ := concat_of_ne_nil hne
  rw [signBit_concat]
  have h1 : toInt σ (L ++ [m]) = sval (bits σ L ++ [m.eval σ]) := by simp [toInt]
  rw [h1]
  exact msb_iff_neg (bits σ L) (m.eval σ)

theorem toNat_eq_zero_iff_toInt (σ : Asg) (bv : Bv) : toNat σ bv = 0 ↔ toInt σ bv = 0 := by
  constructor
  · intro h
    by_cases hne : bv = []
    · subst hne; simp [toInt, sval, msb]
    · apply toInt_eq_of_emod σ bv 0 hne
      · have := two_pow_int_pos (bv.length - 1); omega
      · exact two_pow_int_pos _
      · rw [h]; simp
  · intro h
    have := toInt_emod σ bv
    rw [h] at this
    simp at this
    omega

theorem emod_sub_eq (a b a' b' M : Int) (ha : a % M = a' % M) (hb : b % M = b' % M) :
    (a - b) % M = (a' - b') % M := by
  rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

/-- `denormalization_shift`. -/
theorem denormalizationShift_enc (sp : FSpec) {s : P.St} {fr ex : Bv}
    (hfr : HasBelow.below (P.next s) fr) (hex : HasBelow.below (P.next s) ex) (hex0 : ex ≠ [])
    (hLe : sp.e ≤ ex.length) (h64 : ex.length + 1 ≤ sizeTBits) :
    Encodes P s (denormalizationShift P sp fr ex s) (fun _ => True)
      (fun σ out => out.1.length = max fr.length (sp.f + 3) ∧ out.2.length = ex.length + 1 ∧
        (toInt σ ex < 1 - (sp.bias : Int) →
          toNat σ out.1 = denormVal (toNat σ fr * 2 ^ (max fr.length (sp.f + 3) - fr.length))
            (1 - (sp.bias : Int) - toInt σ ex).toNat ∧
          toInt σ out.2 = -(sp.bias : Int)) ∧
        (1 - (sp.bias : Int) ≤ toInt σ ex →
          toNat σ out.1 = toNat σ fr * 2 ^ (max fr.length (sp.f + 3) - fr.length) ∧
          toInt σ out.2 = toInt σ ex)) := by
  unfold denormalizationShift
  simp only [signExt]
  have hex1 := below_extension hex (ex.length + 1) .signed
  have hL : (extension ex (ex.length + 1) .signed).length = ex.length + 1 := length_extension _ _ _ (by omega)
  have hbias := sp.bias_pos
  have hbe : (2 : Int) ^ (sp.e - 1) = sp.bias + 1 := by
    unfold FSpec.bias
    have : (2 : Nat) ^ (sp.e - 1) ≥ 1 := Nat.two_pow_pos _
    have h2 : (((2 ^ (sp.e - 1) - 1 : Nat) : Int)) = (2 : Int) ^ (sp.e - 1) - 1 := by
      have : ((2 ^ (sp.e - 1) : Nat) : Int) = (2 : Int) ^ (sp.e - 1) := by push_cast; rfl
      omega
    omega
  have hc1 := below_buildConstant (P.next s) (1 - (sp.bias : Int)) (extension ex (ex.length + 1) .signed).length
  refine Encodes.bind (addSub_enc P true (by rw [length_buildConstant]) hc1 hex1) fun l1 b1 => ?_
  refine Encodes.bind (isZero_enc P b1) fun l2 b2 => ?_
  refine Encodes.bind (P.land_enc (Lit.below_not.mpr (below_signBit (Bv.below_mono l2 b1)))
    (Lit.below_not.mpr b2)) fun l3 b3 => ?_
  have hpad0 := pad_props sp (fun _ => false) fr hfr
  have hpl := hpad0.1
  have hfr1 := Bv.below_mono (Nat.le_trans l1 (Nat.le_trans l2 l3)) hpad0.2.2
  have hdist := Bv.below_mono (Nat.le_trans l2 l3) b1
  have hdl : (addSub P (buildConstant (1 - (sp.bias : Int))
      (extension ex (ex.length + 1) .signed).length) (extension ex (ex.length + 1) .signed)
      true s).1.length = ex.length + 1 := by
    rw [addSub_length P _ _ _ _ (by rw [length_buildConstant])]
    rw [length_buildConstant]; exact hL
  refine Encodes.bind (stickyRightShift_enc P (by rw [hdl]; exact h64) hfr1 hdist) fun l4 b4 => ?_
  refine Encodes.bind (P.lor_enc (below_headD b4.1) b4.2) fun l5 b5 => ?_
  have hb5 := Bv.below_mono l5 b4.1
  have hden := Lit.Below.mono (Nat.le_trans l4 l5) b3
  have hdfr : HasBelow.below _ (_ :: (stickyRightShift P _ _ _).1.1.tail) :=
    HasBelow.list_cons.mpr ⟨b5, fun l hl => hb5 l (List.mem_of_mem_tail hl)⟩
  refine Encodes.bind (select_enc P _ _ _ _ (by
      simp only [List.length_cons, List.length_tail, stickyRightShift_length, hpl]; omega) hden hdfr
    (Bv.below_mono (Nat.le_trans l4 l5) hfr1)) fun l6 b6 => ?_
  refine Encodes.bind (select_enc P _ _ _ _ (by rw [length_buildConstant]) (Lit.Below.mono l6 hden)
    (below_buildConstant _ (-(sp.bias : Int)) _) (Bv.below_mono (by omega) hex1)) fun l7 b7 => ?_
  refine Encodes.pure ⟨Bv.below_mono l7 b6, b7⟩ ?_
  intro σ ⟨hl7, hv7⟩ ⟨hl6, hv6⟩ hor ⟨hl4, hv4, hs4⟩ hland hz ⟨hl1, hmod1⟩
  have hpad := pad_props sp σ fr hfr
  have hx1 := toInt_signExt σ ex hex0 (ex.length + 1) (by omega)
  simp only [signExt] at hx1
  have hx1m := toInt_emod σ (extension ex (ex.length + 1) .signed)
  have hx1l := toNat_lt σ (extension ex (ex.length + 1) .signed)
  have hxr := toInt_range σ ex hex0
  have hc1v := toNat_buildConstant_int σ (1 - (sp.bias : Int)) (extension ex (ex.length + 1) .signed).length
  have hLx : 1 ≤ ex.length := by
    cases ex with
    | nil => exact absurd rfl hex0
    | cons _ _ => simp
  have hT : (2 : Int) ^ ex.length = 2 * 2 ^ (ex.length - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have hU : (2 : Int) ^ (sp.e - 1) ≤ 2 ^ (ex.length - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  have hML : (2 : Int) ^ (extension ex (ex.length + 1) .signed).length = 2 * 2 ^ ex.length := by
    rw [hL, Int.pow_succ]; omega
  have hc2 := toInt_buildConstant σ (-(sp.bias : Int)) (extension ex (ex.length + 1) .signed).length
    (by omega) (by rw [hL]; simp only [Nat.add_sub_cancel]; omega)
    (by rw [hL]; simp only [Nat.add_sub_cancel]; omega)
  clear l1 l2 l3 l4 l5 l6 l7 b1 b2 b3 b4 b5 b6 b7 hden hdfr hb5 hfr1 hdist hdl hc1 hex1 hfr hex hpad0
  dsimp only [sub]
  generalize (if fr.length < sp.f + 3 then concatenate (zeros (sp.f + 3 - fr.length)) fr else fr)
    = fr1 at *
  generalize extension ex (ex.length + 1) .signed = ex1 at *
  have hc1l := length_buildConstant (1 - (sp.bias : Int)) ex1.length
  have hc2l := length_buildConstant (-(sp.bias : Int)) ex1.length
  generalize buildConstant (1 - (sp.bias : Int)) ex1.length = c1 at *
  generalize buildConstant (-(sp.bias : Int)) ex1.length = c2 at *
  generalize (addSub P c1 ex1 true s).1 = dist at *
  generalize (addSub P c1 ex1 true s).2 = st1 at *
  generalize (isZero P dist st1).1 = z at *
  generalize (isZero P dist st1).2 = st2 at *
  generalize (P.land (signBit dist).not z.not st2).1 = den at *
  generalize (P.land (signBit dist).not z.not st2).2 = st3 at *
  generalize stickyRightShift P fr1 dist st3 = sh at *
  generalize P.lor (sh.1.1.headD (Lit.const false)) sh.1.2 sh.2 = b0p at *
  generalize select P den (b0p.1 :: sh.1.1.tail) fr1 b0p.2 = fr2p at *
  generalize select P den c2 ex1 fr2p.2 = ex2p at *
  obtain ⟨⟨shf, shs⟩, sht⟩ := sh
  obtain ⟨b0, b0s⟩ := b0p
  obtain ⟨fr2, fr2s⟩ := fr2p
  obtain ⟨ex2, ex2s⟩ := ex2p
  simp only [] at *
  obtain ⟨h, t, rfl⟩ : ∃ h t, shf = h :: t := by
    cases shf with
    | nil => simp at hl4; omega
    | cons h t => exact ⟨h, t, rfl⟩
  have hdl : dist.length = ex1.length := by rw [hl1, hc1l]
  have hdist : toInt σ dist = 1 - (sp.bias : Int) - toInt σ ex := by
    have hne : dist ≠ [] := by apply List.ne_nil_of_length_pos; omega
    apply toInt_eq_of_emod σ dist _ hne
    · rw [hdl, hL]; simp only [Nat.add_sub_cancel]; omega
    · rw [hdl, hL]; simp only [Nat.add_sub_cancel]; omega
    · rw [hdl]
      have h1 : (toNat σ ex1 : Int) % 2 ^ ex1.length = toNat σ ex1 :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx1l)
      have h2 : (toNat σ c1 : Int) % 2 ^ ex1.length = (1 - (sp.bias : Int)) % 2 ^ ex1.length := by
        rw [hc1v, Int.emod_emod]
      have := emod_sub_eq (1 - (sp.bias : Int)) (toInt σ ex1) (toNat σ c1) (toNat σ ex1)
        (2 ^ ex1.length) (by rw [h2]) (by rw [hx1m, h1])
      rw [hx1] at this
      simp only [ite_true, hc1l] at hmod1
      rw [this, hmod1, Int.sub_eq_add_neg]
  have hne : dist ≠ [] := by apply List.ne_nil_of_length_pos; omega
  have hden : Lit.eval σ den = true ↔ toInt σ ex < 1 - (sp.bias : Int) := by
    rw [hland]
    have hs := sign_iff σ dist hne
    have hz0 := toNat_eq_zero_iff_toInt σ dist
    simp only [Lit.eval_not, hz, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    have hsf : (signBit dist).eval σ = false ↔ ¬ toInt σ dist < 0 := by
      rw [← hs]; simp
    rw [hsf, hz0, hdist]
    omega
  have hv6' := select_toNat hv6
  have hv7' := select_toInt hv7
  have hF1 := hpad.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl6]; simp only [List.length_cons, List.length_tail] at hl4 ⊢; omega
  · rw [hl7, hc2l, hL]
  · intro hlt
    have hd := hden.mpr hlt
    rw [hd] at hv6' hv7'
    simp only [ite_true] at hv6' hv7'
    refine ⟨?_, ?_⟩
    · rw [hv6']
      have hy : toNat σ dist = (1 - (sp.bias : Int) - toInt σ ex).toNat := by
        have h1 := toInt_emod σ dist
        rw [hdist, hdl, hML] at h1
        have hy0 : (0 : Int) < 1 - (sp.bias : Int) - toInt σ ex := by omega
        have hy1 : 1 - (sp.bias : Int) - toInt σ ex < 2 * 2 ^ ex.length := by omega
        rw [Int.emod_eq_of_lt (by omega) hy1] at h1
        omega
      rw [← hF1, ← hy]
      simp only [List.tail_cons, toNat_cons, denormVal]
      simp only [toNat_cons] at hv4
      simp only [List.headD_cons] at hor
      generalize toNat σ fr1 / 2 ^ toNat σ dist = Q at *
      generalize toNat σ fr1 % 2 ^ toNat σ dist = R at *
      generalize toNat σ t = T at *
      cases hh : h.eval σ <;> cases hs : shs.eval σ <;> cases hb : b0.eval σ <;>
        simp only [hh, hs, hb, Bool.or_self, Bool.or_false, Bool.or_true,
          reduceCtorEq] at hor hs4 hv4 ⊢ <;> simp at hv4 hs4 ⊢ <;> first | omega | (split <;> omega)
    · rw [hv7', hc2]
  · intro hge
    have hd : Lit.eval σ den = false := by
      cases hh : Lit.eval σ den
      · rfl
      · have := hden.mp hh; omega
    rw [hd] at hv6' hv7'
    simp only [Bool.false_eq_true, ite_false] at hv6' hv7'
    exact ⟨by rw [hv6', hF1], by rw [hv7', hx1]⟩

end Floatbv
