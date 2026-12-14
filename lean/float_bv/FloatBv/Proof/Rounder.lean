/-
Module: the rounder of `float_bvt` rounds correctly

`rounder(src, rm, spec)` packs the unpacked float `src` into the format.
Its result decodes to the IEEE 754 rounding (`roundVal` of
`../floatbv/Floatbv/Spec/Round.lean`) of the exact value `src` denotes
(`ufVal`), except that under round-to-away an overflow gives the largest
finite value instead of infinity (finding G1 in `AUDIT.md`): the theorem is
stated for the actual behaviour, `roundValC`, and `roundValC_eq_roundVal`
says that this is `roundVal` for every other mode and for every input that
does not overflow.
-/

import FloatBv.Proof.RounderPost

namespace FloatBv

open Flattening Floatbv

variable (sp : FSpec)

/-- `roundVal`, with the overflow rule of `round_exponent`: round-to-away
is missing from `overflow_to_inf` (finding G1). -/
def roundValC (rm : RM) : XVal → FVal
  | .nan => .nan
  | .inf s => .inf s
  | .fin s M X =>
    let N := roundMag sp rm s M X
    if N ≤ sp.maxN then .fin s N
    else if otiC rm s then .inf s else .fin s sp.maxN

theorem otiC_eq (rm : RM) (s : Bool) (h : rm ≠ .away) : otiC rm s = overflowToInf rm s := by
  cases rm <;> simp [otiC, overflowToInf] at * <;> cases s <;> simp

/-- Except for round-to-away, `roundValC` is IEEE rounding. -/
theorem roundValC_eq_roundVal (rm : RM) (h : rm ≠ .away) (x : XVal) :
    roundValC sp rm x = roundVal sp rm x := by
  cases x with
  | nan => rfl
  | inf s => rfl
  | fin s M X =>
    unfold roundValC roundVal
    simp only [otiC_eq rm s h]

/-- Under round-to-away the two differ only on overflow. -/
theorem roundValC_away_of_noOverflow (x : XVal) (s : Bool) (M : Nat) (X : Int)
    (hx : x = .fin s M X) (h : roundMag sp .away s M X ≤ sp.maxN) :
    roundValC sp .away x = roundVal sp .away x := by
  subst hx
  unfold roundValC roundVal
  simp only [h, ite_true]

/-- Under round-to-away, an overflow is the largest finite value, where IEEE says
infinity. -/
theorem roundValC_away_overflow (s : Bool) (M : Nat) (X : Int)
    (h : sp.maxN < roundMag sp .away s M X) :
    roundValC sp .away (.fin s M X) = .fin s sp.maxN ∧
    roundVal sp .away (.fin s M X) = .inf s := by
  unfold roundValC roundVal
  have : ¬ roundMag sp .away s M X ≤ sp.maxN := by omega
  simp [this, otiC, overflowToInf]

/-- The exponent `rounder` sign-extends to before `normalization_shift`. -/
def rounderEx0 (u : UFloat) : BV :=
  if u.exponent.w < max (addressBits sp.f) sp.e + 1 then
    u.exponent.resize true (max (addressBits sp.f) sp.e + 1) else u.exponent

/-- The width of the exponent after `normalization_shift`. -/
def rounderExt (u : UFloat) : Nat :=
  max (addressBits u.fraction.w) ((rounderEx0 sp u).w + 1)

theorem rounderEx0_spec (u : UFloat) (hex1 : 1 ≤ u.exponent.w) (wfe : u.exponent.Wf) :
    (rounderEx0 sp u).toInt = u.exponent.toInt ∧ (rounderEx0 sp u).Wf ∧
    max (addressBits sp.f) sp.e + 1 ≤ (rounderEx0 sp u).w ∧ u.exponent.w ≤ (rounderEx0 sp u).w := by
  unfold rounderEx0
  by_cases h : u.exponent.w < max (addressBits sp.f) sp.e + 1
  · simp only [h, ite_true]
    obtain ⟨h1, h2, h3⟩ := resize_toInt u.exponent (max (addressBits sp.f) sp.e + 1) hex1 (by omega) wfe
    exact ⟨h1, h3, by rw [h2]; exact Nat.le_refl _, by rw [h2]; omega⟩
  · simp only [h, ite_false]
    exact ⟨trivial, wfe, by omega, Nat.le_refl _⟩

theorem rounder_def (b : RMBits) (u : UFloat) :
    rounder sp b u = pack (bias sp (roundExponent sp b (roundFraction sp b
      { sign := u.sign, infinity := u.infinity, zero := false, NaN := u.NaN,
        fraction := (denormalizationShift sp (normalizationShift u.fraction (rounderEx0 sp u)).1
          (normalizationShift u.fraction (rounderEx0 sp u)).2).1,
        exponent := (denormalizationShift sp (normalizationShift u.fraction (rounderEx0 sp u)).1
          (normalizationShift u.fraction (rounderEx0 sp u)).2).2 }))) := rfl

theorem rounder_spec (b : RMBits) (rm : RM) (hb : b.Denotes rm) (u : UFloat)
    (hn : 2 ≤ u.fraction.w) (wff : u.fraction.Wf) (hex1 : 1 ≤ u.exponent.w)
    (wfe : u.exponent.Wf)
    (hfit : -(2 ^ (rounderExt sp u - 1) : Int) ≤ u.exponent.toInt - ((u.fraction.w : Int) - 1)) :
    (rounder sp b u).w = sp.width ∧ dec sp (rounder sp b u) = roundValC sp rm (ufVal u) := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := rounderEx0_spec sp u hex1 wfe
  rw [rounder_def]
  have hnn2wf : (normalizationShift u.fraction (rounderEx0 sp u)).2.Wf := sub_wf _ _
  have hnorm := normalizationShift_spec u.fraction (rounderEx0 sp u) hn wff (by omega) hx2
  simp only [] at hnorm
  obtain ⟨hw1, hw2, hz, hfin⟩ := hnorm
  generalize hnn : normalizationShift u.fraction (rounderEx0 sp u) = nn at *
  obtain ⟨nf, ns⟩ := nn
  simp only [] at hw1 hw2 hz hfin hnn2wf
  have hextdef : rounderExt sp u = max (addressBits u.fraction.w) ((rounderEx0 sp u).w + 1) := rfl
  have hext : sp.e + 2 ≤ rounderExt sp u := by
    have : (rounderEx0 sp u).w + 1 ≤ rounderExt sp u := Nat.le_max_right _ _
    have := Nat.le_max_left (addressBits sp.f) sp.e
    omega
  have hext1 : (rounderEx0 sp u).w + 1 ≤ rounderExt sp u := Nat.le_max_right _ _
  rw [hextdef] at hfit hext hext1
  -- the denormalization shift
  have hnfwf : nf.Wf := by
    by_cases hM : u.fraction.v = 0
    · have := hz hM
      unfold BV.Wf; rw [this]; exact Nat.two_pow_pos _
    · obtain ⟨hlo, hhi⟩ : 2 ^ (Nat.log2 u.fraction.v) ≤ u.fraction.v ∧
          u.fraction.v < 2 ^ (Nat.log2 u.fraction.v + 1) :=
        ⟨Nat.log2_self_le hM, Nat.lt_log2_self⟩
      have hbn : Nat.log2 u.fraction.v + 1 ≤ u.fraction.w := by
        have := (Nat.log2_lt hM).mpr (by have := wff; unfold BV.Wf at this; exact this)
        omega
      have := (hfin (Nat.log2 u.fraction.v + 1) (by omega) hbn (by simpa using hlo) hhi (by
        have : ((u.fraction.w - (Nat.log2 u.fraction.v + 1) : Nat) : Int) ≤ (u.fraction.w : Int) - 1 := by
          omega
        omega)).1
      unfold BV.Wf; rw [this]
      show u.fraction.v * 2 ^ (u.fraction.w - (Nat.log2 u.fraction.v + 1)) < 2 ^ u.fraction.w
      calc u.fraction.v * 2 ^ (u.fraction.w - (Nat.log2 u.fraction.v + 1))
          < 2 ^ (Nat.log2 u.fraction.v + 1) * 2 ^ (u.fraction.w - (Nat.log2 u.fraction.v + 1)) :=
            Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
        _ = 2 ^ u.fraction.w := by rw [← Nat.pow_add]; congr 1; omega
  have hds := denormalizationShift_spec sp nf ns (by omega) hnfwf (by omega) (by omega) hnn2wf
  simp only [] at hds
  dsimp only
  generalize hden : denormalizationShift sp nf ns = den at *
  obtain ⟨df, de⟩ := den
  simp only [] at hds ⊢
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hds
  have hnfw : nf.w = u.fraction.w := hw1
  have hnsw : ns.w = max (addressBits u.fraction.w) ((rounderEx0 sp u).w + 1) := hw2
  by_cases hM : u.fraction.v = 0
  · -- a zero fraction stays zero
    have hnf0 : nf.v = 0 := hz hM
    have hdf : df = ⟨nf.w + (if nf.w < sp.f + 3 then sp.f + 3 - nf.w else 0), 0⟩ := by
      by_cases hc : 1 - (sp.bias : Int) ≤ ns.toInt
      · rw [(hd4 hc).1, hnf0]; simp
      · have hc' : ns.toInt < 1 - (sp.bias : Int) := by omega
        obtain ⟨D, hD⟩ : ∃ D : Nat, (D : Int) = 1 - (sp.bias : Int) - ns.toInt :=
          ⟨(1 - (sp.bias : Int) - ns.toInt).toNat, by omega⟩
        rw [(hd5 hc' D hD).1, hnf0]; simp
    have hW : sp.f + 3 ≤ nf.w + (if nf.w < sp.f + 3 then sp.f + 3 - nf.w else 0) := by
      by_cases h : nf.w < sp.f + 3 <;> simp [h] <;> omega
    have hext2 : 0 < 2 ^ (nf.w + (if nf.w < sp.f + 3 then sp.f + 3 - nf.w else 0)) :=
      Nat.two_pow_pos _
    have hinc : incN rm u.sign 0 (nf.w + (if nf.w < sp.f + 3 then sp.f + 3 - nf.w else 0) - (sp.f + 1)) = 0 := by
      unfold incN
      simp only [Nat.zero_div, Nat.zero_mod]
      rw [roundUp_zero rm u.sign 0 _ (by omega)]
      rfl
    have hpost := post_spec sp b rm hb
      { sign := u.sign, infinity := u.infinity, zero := false, NaN := u.NaN, fraction := df,
        exponent := de }
      (nf.w + (if nf.w < sp.f + 3 then sp.f + 3 - nf.w else 0)) 0 hdf hW hext2
      (by show sp.e + 1 ≤ de.w; omega) hd3 de.toInt rfl 0 0 0 de.toInt
      (by simp) (by simp [hinc])
      (by have h1 := Nat.two_pow_pos (sp.f + 1); split <;> omega)
      (by have h1 := Nat.two_pow_pos (sp.f + 1); have h2 := Nat.two_pow_pos sp.f; split <;> omega)
      (fun h => by
        exfalso
        rcases h with h | ⟨_, h⟩
        · have := Nat.two_pow_pos (sp.f + 1); omega
        · have := Nat.two_pow_pos sp.f; omega)
      (Or.inl rfl) (Nat.two_pow_pos _)
    refine ⟨hpost.1, ?_⟩
    rw [hpost.2]
    simp only [ne_eq, not_true_eq_false, and_false, ite_false]
    unfold ufVal roundValC
    simp only []
    cases u.NaN <;> cases u.infinity <;> simp [roundMag, hM, Nat.zero_le]
  · obtain ⟨hlo0, hhi0⟩ : 2 ^ (Nat.log2 u.fraction.v) ≤ u.fraction.v ∧
        u.fraction.v < 2 ^ (Nat.log2 u.fraction.v + 1) :=
      ⟨Nat.log2_self_le hM, Nat.lt_log2_self⟩
    obtain ⟨bb, hbb⟩ : ∃ bb, bb = Nat.log2 u.fraction.v + 1 := ⟨_, rfl⟩
    have hbb1 : 1 ≤ bb := by omega
    have hlo : 2 ^ (bb - 1) ≤ u.fraction.v := by
      rw [show bb - 1 = Nat.log2 u.fraction.v by omega]; exact hlo0
    have hhi : u.fraction.v < 2 ^ bb := by rw [hbb]; exact hhi0
    have hbn : bb ≤ u.fraction.w := by
      have := (Nat.log2_lt hM).mpr (by have := wff; unfold BV.Wf at this; exact this)
      omega
    obtain ⟨hfn, hsn⟩ := hfin bb hbb1 hbn hlo hhi (by
      have : ((u.fraction.w - bb : Nat) : Int) ≤ (u.fraction.w : Int) - 1 := by omega
      omega)
    subst hfn
    simp only [] at hd1 hd2 hd3 hd4 hd5 hnfw hnsw hsn
    have hlogeq : Nat.log2 u.fraction.v + 1 = bb := hbb.symm
    obtain ⟨pad, hpad⟩ : ∃ pad, pad = (if u.fraction.w < sp.f + 3 then sp.f + 3 - u.fraction.w else 0) :=
      ⟨_, rfl⟩
    rw [← hpad] at hd1 hd4 hd5
    have hWf3 : sp.f + 3 ≤ u.fraction.w + pad := by
      rw [hpad]; by_cases h : u.fraction.w < sp.f + 3 <;> simp [h] <;> omega
    -- the fraction after normalization and padding
    have hAden : u.fraction.v * 2 ^ (u.fraction.w - bb) * 2 ^ pad =
        u.fraction.v * 2 ^ ((u.fraction.w - bb) + pad) := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
    rw [hAden] at hd4 hd5
    -- parameters of the arithmetic
    obtain ⟨X, hX⟩ : ∃ X : Int, X = u.exponent.toInt - ((u.fraction.w : Int) - 1) := ⟨_, rfl⟩
    obtain ⟨E1, hE1⟩ : ∃ E1 : Int, E1 = X + bb - 1 := ⟨_, rfl⟩
    have hnsE : ns.toInt = E1 := by
      rw [hsn, hx1, hE1, hX]; omega
    obtain ⟨A, hA⟩ : ∃ A, A = u.fraction.v * 2 ^ ((u.fraction.w - bb) + pad) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = u.fraction.w + pad := ⟨_, rfl⟩
    have hA1 : 2 ^ (W - 1) ≤ A := by
      have : 2 ^ (bb - 1) * 2 ^ ((u.fraction.w - bb) + pad) ≤ A := by
        rw [hA]; exact Nat.mul_le_mul_right _ hlo
      rw [← Nat.pow_add] at this
      have e : bb - 1 + ((u.fraction.w - bb) + pad) = W - 1 := by omega
      rwa [e] at this
    have hA2 : A < 2 ^ W := by
      have : A < 2 ^ bb * 2 ^ ((u.fraction.w - bb) + pad) := by
        rw [hA]; exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
      rw [← Nat.pow_add] at this
      have e : bb + ((u.fraction.w - bb) + pad) = W := by omega
      rwa [e] at this
    obtain ⟨D, hD⟩ : ∃ D, D = (if 1 - (sp.bias : Int) ≤ E1 then 0 else (1 - (sp.bias : Int) - E1).toNat) :=
      ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = (A / 2 ^ D) ||| (if A % 2 ^ D = 0 then 0 else 1) := ⟨_, rfl⟩
    obtain ⟨Ed, hEd⟩ : ∃ Ed : Int, Ed = (if 1 - (sp.bias : Int) ≤ E1 then E1 else -(sp.bias : Int)) :=
      ⟨_, rfl⟩
    have hdfde : df = ⟨W, R⟩ ∧ de.toInt = Ed := by
      by_cases hc : 1 - (sp.bias : Int) ≤ E1
      · have hD0 : D = 0 := by rw [hD]; simp [hc]
        have h4 := hd4 (by omega)
        refine ⟨?_, ?_⟩
        · rw [h4.1, hR, hD0, hW, hA]; simp [Nat.mod_one]
        · rw [h4.2, hnsE, hEd]; simp [hc]
      · have hc' : ns.toInt < 1 - (sp.bias : Int) := by omega
        have hD1 : D = (1 - (sp.bias : Int) - E1).toNat := by rw [hD]; simp [hc]
        have h5 := hd5 hc' D (by omega)
        refine ⟨?_, ?_⟩
        · rw [h5.1, hR, hW, hA]
        · rw [h5.2, hEd]; simp [hc]
    obtain ⟨extra, hextra⟩ : ∃ extra, extra = W - (sp.f + 1) := ⟨_, rfl⟩
    obtain ⟨m0, hm0⟩ : ∃ m0, m0 = R / 2 ^ extra := ⟨_, rfl⟩
    obtain ⟨MN, hMN⟩ : ∃ MN, MN = m0 + incN rm u.sign R extra := ⟨_, rfl⟩
    obtain ⟨F2, hF2⟩ : ∃ F2, F2 = (if MN = 2 ^ (sp.f + 1) then 2 ^ sp.f else MN) := ⟨_, rfl⟩
    obtain ⟨Ed', hEd'⟩ : ∃ Ed' : Int, Ed' = Ed +
        (if MN = 2 ^ (sp.f + 1) ∨ (m0 < 2 ^ sp.f ∧ MN = 2 ^ sp.f) then 1 else 0) := ⟨_, rfl⟩
    obtain ⟨hR2, hm0lt, hMNle, hInv, hNcore, hT⟩ := layer1 sp rm u.sign W A D R extra m0 MN F2 E1
      Ed Ed' (by omega) hA1 hA2 hextra hD hR hm0 hMN hF2 hEd hEd'
    have hmag := layer2 sp rm u.sign u.fraction.v bb u.fraction.w pad W A D R extra m0 MN
      ((u.fraction.w - bb) + pad) X E1 hbb1 hlo hhi hbn hW (by omega) rfl hA hE1 hextra hD hR hm0 hMN
    -- the exponent range
    obtain ⟨k0, hk0⟩ : ∃ k0, u.exponent.w = k0 + 1 := ⟨u.exponent.w - 1, by omega⟩
    have hrg := toInt_range k0 u.exponent hk0 wfe
    have hk0e : k0 < max (addressBits u.fraction.w) ((rounderEx0 sp u).w + 1) := by omega
    have hp : 2 ^ k0 < 2 ^ (max (addressBits u.fraction.w) ((rounderEx0 sp u).w + 1)) :=
      Nat.pow_lt_pow_right (by decide) hk0e
    have hI0 : ((2 ^ k0 : Nat) : Int) = 2 ^ k0 := by push_cast; rfl
    have hI1 : ((2 ^ (max (addressBits u.fraction.w) ((rounderEx0 sp u).w + 1)) : Nat) : Int) =
        2 ^ (max (addressBits u.fraction.w) ((rounderEx0 sp u).w + 1)) := by push_cast; rfl
    have hEdle : Ed + 1 ≤ 2 ^ k0 := by
      have hb1 := bias_ge1 sp
      rw [hEd]
      by_cases hc : 1 - (sp.bias : Int) ≤ E1
      · simp only [hc, ite_true]
        rw [hE1, hX]
        omega
      · simp only [hc, ite_false]
        have : (0 : Int) ≤ 2 ^ k0 := by omega
        omega
    obtain ⟨hdfv, hdet⟩ := hdfde
    have hpost := post_spec sp b rm hb
      { sign := u.sign, infinity := u.infinity, zero := false, NaN := u.NaN, fraction := df,
        exponent := de }
      W R hdfv (by omega) hR2 (by show sp.e + 1 ≤ de.w; omega) hd3 Ed hdet m0 MN F2 Ed'
      (by rw [hm0, hextra]) (by rw [hMN, hextra]) hF2 hEd'
      (fun _ => by
        show Ed + 1 < 2 ^ (de.w - 1)
        rw [hd2, hnsw, Nat.add_sub_cancel]
        omega)
      (by
        rcases hInv with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
      (by
        rw [hF2]
        split
        · omega
        · omega)
    refine ⟨hpost.1, ?_⟩
    rw [hpost.2]
    rw [hNcore, hmag]
    unfold ufVal roundValC
    simp only []
    have hXe : u.exponent.toInt - ((u.fraction.w : Int) - 1) = X := hX.symm
    rw [hXe]
    cases hnan : u.NaN
    · cases hinf : u.infinity
      · simp only [Bool.false_eq_true, ite_false]
        have hT' := hT
        by_cases hov : sp.maxN < roundMag sp rm u.sign u.fraction.v X
        · have h1 := hT'.mpr (by rw [hmag]; exact hov)
          have h2 : ¬ roundMag sp rm u.sign u.fraction.v X ≤ sp.maxN := by omega
          have hc : (((sp.maxExp : Int) - sp.bias ≤ Ed' ∧ F2 ≠ 0)) = True := eq_true h1
          simp only [hc, h2, ite_true, ite_false]
        · have h1 : ¬ ((sp.maxExp : Int) - sp.bias ≤ Ed' ∧ F2 ≠ 0) := fun h =>
            hov (by have := hT'.mp h; rwa [hmag] at this)
          have h2 : roundMag sp rm u.sign u.fraction.v X ≤ sp.maxN := by omega
          have hc : (((sp.maxExp : Int) - sp.bias ≤ Ed' ∧ F2 ≠ 0)) = False := eq_false h1
          simp only [hc, h2, ite_true, ite_false]
      · simp
    · simp

end FloatBv
