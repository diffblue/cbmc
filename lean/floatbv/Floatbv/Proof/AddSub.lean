/-
Module: `add_sub` is IEEE addition and subtraction

`addSub_enc`: for two patterns of a format `(f, e)`, in every mode the mode
literals denote, `add_sub(src1, src2, subtract)` returns the pattern of
`addSubSpec`: the IEEE 754 sum or difference of the values (§6.1 NaN and
infinity, §6.3 the sign of an exact zero, §7.2 `inf - inf`, §4.3 rounding),
rounded with the overflow rule of the C++ (finding G1).

The hypotheses on the format are those of `roundAndPack_correct`, plus the
facts `limit_distance` needs: the distance has `address_bits(f+3) ≤ e+1`
bits (so that `erase` stays inside the vector) and fits `std::size_t`.
`AddSubDistPat` is finding G3: the circuit caps the alignment shift at
`2^nb - 1`, `nb = address_bits(f+3)`; that is enough unless `f + 3 = 2^nb`,
where an exponent difference of `2^nb` or more gives a wrong round-to-nearest
result.  The theorem assumes the cap is enough.
-/

import Floatbv.Proof.AddSubUnpack

namespace Floatbv

open Flattening

variable (P : PropIface)

/-- The alignment cap of `limit_distance` is enough for these two patterns:
`f + 3` is not a power of two, or the exponent difference of two finite
operands is below `2^nb`. -/
def AddSubDistPat (sp : FSpec) (σ : Asg) (src1 src2 : Bv) : Prop :=
  (decodeBv sp σ src1).isNaN = false → (decodeBv sp σ src1).isInf = false →
  (decodeBv sp σ src2).isNaN = false → (decodeBv sp σ src2).isInf = false →
    sp.f + 3 < 2 ^ addressBits (sp.f + 3) ∨
    (expVal sp (expField sp (bits σ src1)) - expVal sp (expField sp (bits σ src2))).natAbs <
      2 ^ addressBits (sp.f + 3)

theorem addSubOp2_below {n : Nat} (subtract : Bool) {u : UFloat} (h : HasBelow.below n u) :
    HasBelow.below n (addSubOp2 subtract u) := by
  cases subtract
  · exact h
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨Lit.below_not.mpr h1, h2, h3, h4, h5, h6⟩

theorem addSub_finOK (sp : FSpec) {σ : Asg} {src : Bv} {u : UFloat} (hU : UnpackSpec sp σ src u)
    (subtract : Bool) : AddSubFinOK sp σ u ∧ AddSubFinOK sp σ (addSubOp2 subtract u) := by
  obtain ⟨-, -, hf⟩ := unpack_cases sp hU
  obtain ⟨pn, pi, pf, pe, -⟩ := addSubOp2_props subtract u σ
  have h1 : AddSubFinOK sp σ u := by
    intro hn hi
    obtain ⟨N, -, -, h3, h4⟩ := hf hn hi
    exact ⟨h3, h4⟩
  refine ⟨h1, ?_⟩
  intro hn hi
  rw [pn] at hn; rw [pi] at hi
  rw [pe, pf]
  exact h1 hn hi

theorem addSub_distOK (sp : FSpec) {σ : Asg} {src1 src2 : Bv} {u1 u2 : UFloat}
    (hU1 : UnpackSpec sp σ src1 u1) (hU2 : UnpackSpec sp σ src2 u2) (subtract : Bool)
    (h : AddSubDistPat sp σ src1 src2) : AddSubDistOK sp σ u1 (addSubOp2 subtract u2) := by
  obtain ⟨pn, pi, pf, pe, -⟩ := addSubOp2_props subtract u2 σ
  intro n1 i1 n2 i2
  rw [pn] at n2; rw [pi] at i2
  rw [pe]
  have := h (by rw [← hU1.nan]; exact n1) (by rw [← hU1.inf]; exact i1)
    (by rw [← hU2.nan]; exact n2) (by rw [← hU2.inf]; exact i2)
  rw [hU1.exponent_val, hU2.exponent_val]
  exact this

theorem addSub_enc (sp : FSpec) {s : P.St} {mb : ModeBits} (subtract : Bool) {src1 src2 : Bv}
    (hw1 : WF sp src1) (hw2 : WF sp src2)
    (hb1 : HasBelow.below (P.next s) src1) (hb2 : HasBelow.below (P.next s) src2)
    (hmb : mb.Below (P.next s))
    (hnb : addressBits (sp.f + 3) ≤ sp.e + 1) (hnb64 : addressBits (sp.f + 3) ≤ sizeTBits)
    (hwide : sp.f + 6 + 2 ^ sp.e ≤ 2 ^ (max (addressBits sp.f) sp.e + 1) + 1)
    (hsz : max (addressBits sp.f) sp.e + 3 ≤ sizeTBits ∧ addressBits (sp.f + 6) + 1 ≤ sizeTBits) :
    Encodes P s (addSub P sp mb subtract src1 src2 s) (fun _ => True)
      (fun σ r => r.length = sp.width ∧
        ∀ rm, mb.Denotes σ rm → AddSubDistPat sp σ src1 src2 →
          decodeBv sp σ r = addSubSpec sp rm subtract (decodeBv sp σ src1) (decodeBv sp σ src2)) := by
  unfold addSub
  simp only []
  refine Encodes.bind (unpack_enc P sp hw1 hb1) fun l1 b1 => ?_
  refine Encodes.bind (unpack_enc P sp hw2 (HasBelow.mono l1 hb2)) fun l2 b2 => ?_
  have hf1 := unpack_fraction_length P sp hw1 s
  have he1 := unpack_exponent_length P sp hw1 s
  have hf2 := unpack_fraction_length P sp hw2 (unpack P sp src1 s).2
  have he2 := unpack_exponent_length P sp hw2 (unpack P sp src1 s).2
  show Encodes P _ (addSubCore P sp mb _ (addSubOp2 subtract _) _) _ _
  refine (addSubCore_enc P sp (mb := mb) (ModeBits.Below.mono (by omega) hmb)
    (HasBelow.mono (by omega) b1) (addSubOp2_below subtract b2) hf1 (by
      cases subtract <;> simpa [addSubOp2] using hf2) he1 (by
      cases subtract <;> simpa [addSubOp2] using he2) hnb hnb64 hwide hsz).mono ?_
  intro σ _ hcore hU2 hU1
  refine ⟨hcore.1, fun rm hD hdist => ?_⟩
  rw [hcore.2 rm hD (addSub_finOK sp hU1 subtract).1 (addSub_finOK sp hU2 subtract).2
    (addSub_distOK sp hU1 hU2 subtract hdist)]
  exact addSub_decode_eq sp rm subtract hU1 hU2

/-- `add_sub` is IEEE addition/subtraction in every format where `f + 3` is
not a power of two, with no assumption on the operands. -/
theorem addSub_enc_ieee (sp : FSpec) {s : P.St} {mb : ModeBits} (subtract : Bool)
    {src1 src2 : Bv}
    (hw1 : WF sp src1) (hw2 : WF sp src2)
    (hb1 : HasBelow.below (P.next s) src1) (hb2 : HasBelow.below (P.next s) src2)
    (hmb : mb.Below (P.next s))
    (hnb : addressBits (sp.f + 3) ≤ sp.e + 1) (hnb64 : addressBits (sp.f + 3) ≤ sizeTBits)
    (hwide : sp.f + 6 + 2 ^ sp.e ≤ 2 ^ (max (addressBits sp.f) sp.e + 1) + 1)
    (hsz : max (addressBits sp.f) sp.e + 3 ≤ sizeTBits ∧ addressBits (sp.f + 6) + 1 ≤ sizeTBits)
    (hpow : sp.f + 3 < 2 ^ addressBits (sp.f + 3)) :
    Encodes P s (addSub P sp mb subtract src1 src2 s) (fun _ => True)
      (fun σ r => r.length = sp.width ∧
        ∀ rm, mb.Denotes σ rm →
          decodeBv sp σ r = addSubSpec sp rm subtract (decodeBv sp σ src1) (decodeBv sp σ src2)) :=
  (addSub_enc P sp subtract hw1 hw2 hb1 hb2 hmb hnb hnb64 hwide hsz).mono
    fun _ _ h => ⟨h.1, fun rm hD => h.2 rm hD (fun _ _ _ _ => Or.inl hpow)⟩

/-- The format hypotheses hold for binary16, bfloat16, binary32, binary64 and binary128, and
`f + 3` is not a power of two in any of them. -/
theorem addSub_standard_formats (f e : Nat) (h : (f = 10 ∧ e = 5) ∨ (f = 23 ∧ e = 8) ∨
    (f = 52 ∧ e = 11) ∨ (f = 112 ∧ e = 15) ∨ (f = 7 ∧ e = 8)) :
    addressBits (f + 3) ≤ e + 1 ∧ addressBits (f + 3) ≤ sizeTBits ∧
    f + 6 + 2 ^ e ≤ 2 ^ (max (addressBits f) e + 1) + 1 ∧
    (max (addressBits f) e + 3 ≤ sizeTBits ∧ addressBits (f + 6) + 1 ≤ sizeTBits) ∧
    f + 3 < 2 ^ addressBits (f + 3) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

end Floatbv
