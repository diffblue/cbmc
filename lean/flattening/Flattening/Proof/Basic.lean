/-
Module: Basic facts about literals, values, and `Encodes`

The composition rule `Encodes.seq` is what keeps the proofs of the
composite functions short: a function that calls `f` and then `g` encodes
what `f` and `g` encode, glued by arithmetic.
-/

import Flattening.Spec.Circuit

namespace Flattening

/-! ## `if` with a proved condition (core's `if_pos`/`if_neg` are deprecated) -/

theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-! ## Literals -/

@[simp] theorem Lit.eval_not (σ : Asg) (l : Lit) : l.not.eval σ = !l.eval σ := by
  cases l <;> simp [Lit.not, Lit.eval]

@[simp] theorem Lit.eval_var_false (σ : Asg) (v : Nat) :
    (Lit.var v false).eval σ = σ v := by simp [Lit.eval]

@[simp] theorem Lit.eval_const (σ : Asg) (b : Bool) : (Lit.const b).eval σ = b := rfl

@[simp] theorem Lit.below_not {n : Nat} {l : Lit} : l.not.Below n ↔ l.Below n := by
  cases l <;> simp [Lit.not, Lit.Below]

@[simp] theorem Lit.below_const (n : Nat) (b : Bool) : (Lit.const b).Below n := trivial

theorem Lit.Below.mono {n m : Nat} {l : Lit} (h : n ≤ m) (hl : l.Below n) : l.Below m :=
  HasBelow.mono (α := Lit) h hl

theorem Lit.eval_agree {n : Nat} {σ σ' : Asg} {l : Lit} (h : Agree n σ σ')
    (hl : l.Below n) : l.eval σ = l.eval σ' := by
  cases l with
  | const b => rfl
  | var v neg => simp only [Lit.eval, h v hl]

theorem Lit.isConst_eval {l : Lit} (h : l.isConst = true) (σ σ' : Asg) :
    l.eval σ = l.eval σ' := by
  cases l with
  | const b => rfl
  | var v neg => simp [Lit.isConst] at h

theorem Lit.isTrue_eval {l : Lit} (h : l.isTrue = true) (σ : Asg) : l.eval σ = true := by
  cases l with
  | const b => simpa [Lit.isTrue, Lit.eval] using h
  | var v neg => simp [Lit.isTrue] at h

theorem Lit.isFalse_eval {l : Lit} (h : l.isFalse = true) (σ : Asg) : l.eval σ = false := by
  cases l with
  | const b => simpa [Lit.isFalse, Lit.eval] using h
  | var v neg => simp [Lit.isFalse] at h

theorem Lit.isConst_iff (l : Lit) : l.isConst = true ↔ ∃ b, l = Lit.const b := by
  cases l <;> simp [Lit.isConst]

/-! ## Agreement -/

theorem Agree.refl (n : Nat) (σ : Asg) : Agree n σ σ := fun _ _ => rfl

theorem Agree.trans {n : Nat} {σ₁ σ₂ σ₃ : Asg} (h₁ : Agree n σ₁ σ₂) (h₂ : Agree n σ₂ σ₃) :
    Agree n σ₁ σ₃ := fun v hv => (h₁ v hv).trans (h₂ v hv)

theorem Agree.mono {n m : Nat} {σ σ' : Asg} (h : Agree m σ σ') (hnm : n ≤ m) :
    Agree n σ σ' := fun v hv => h v (Nat.lt_of_lt_of_le hv hnm)

theorem Agree.symm {n : Nat} {σ σ' : Asg} (h : Agree n σ σ') : Agree n σ' σ :=
  fun v hv => (h v hv).symm

/-- `σ` with variable `v` set to `b`. -/
def Asg.set (σ : Asg) (v : Nat) (b : Bool) : Asg := fun w => if w = v then b else σ w

theorem Asg.agree_set {n v : Nat} (σ : Asg) (b : Bool) (h : n ≤ v) :
    Agree n σ (σ.set v b) := by
  intro w hw
  have : w ≠ v := by omega
  simp [Asg.set, this]

@[simp] theorem Asg.set_same (σ : Asg) (v : Nat) (b : Bool) : σ.set v b v = b := by
  simp [Asg.set]

theorem Asg.set_other (σ : Asg) {v w : Nat} (b : Bool) (h : w ≠ v) : σ.set v b w = σ w := by
  simp [Asg.set, h]

/-! ## Vectors of literals -/

theorem Bv.below_iff {n : Nat} {bv : Bv} :
    HasBelow.below n bv ↔ ∀ l ∈ bv, l.Below n := Iff.rfl

theorem Bv.below_mono {n m : Nat} {bv : Bv} (h : n ≤ m) (hb : HasBelow.below n bv) :
    HasBelow.below m bv := HasBelow.mono h hb

@[simp] theorem Bv.below_nil (n : Nat) : HasBelow.below n ([] : Bv) := by
  intro a ha; cases ha

@[simp] theorem Bv.below_cons {n : Nat} {l : Lit} {bv : Bv} :
    HasBelow.below n (l :: bv) ↔ l.Below n ∧ HasBelow.below n bv := by
  constructor
  · intro h; exact ⟨h l (List.mem_cons_self ..), fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
  · intro h a ha
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact h.1
    | inr hm => exact h.2 a hm

@[simp] theorem Bv.below_append {n : Nat} {a b : Bv} :
    HasBelow.below n (a ++ b) ↔ HasBelow.below n a ∧ HasBelow.below n b := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

@[simp] theorem HasBelow.list_nil {α : Type} [HasBelow α] (n : Nat) :
    HasBelow.below n ([] : List α) := by
  intro a ha; cases ha

@[simp] theorem HasBelow.list_cons {α : Type} [HasBelow α] {n : Nat} {x : α} {xs : List α} :
    HasBelow.below n (x :: xs) ↔ HasBelow.below n x ∧ HasBelow.below n xs := by
  constructor
  · intro h; exact ⟨h x (List.mem_cons_self ..), fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
  · intro h a ha
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact h.1
    | inr hm => exact h.2 a hm

@[simp] theorem HasBelow.list_append {α : Type} [HasBelow α] {n : Nat} {xs ys : List α} :
    HasBelow.below n (xs ++ ys) ↔ HasBelow.below n xs ∧ HasBelow.below n ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

@[simp] theorem HasBelow.lit_iff {n : Nat} {l : Lit} : HasBelow.below n l ↔ l.Below n := Iff.rfl

theorem bits_agree {n : Nat} {σ σ' : Asg} {bv : Bv} (h : Agree n σ σ')
    (hb : HasBelow.below n bv) : bits σ bv = bits σ' bv := by
  induction bv with
  | nil => rfl
  | cons l bv ih =>
    rw [Bv.below_cons] at hb
    show l.eval σ :: bits σ bv = l.eval σ' :: bits σ' bv
    rw [Lit.eval_agree h hb.1, ih hb.2]

theorem toNat_agree {n : Nat} {σ σ' : Asg} {bv : Bv} (h : Agree n σ σ')
    (hb : HasBelow.below n bv) : toNat σ bv = toNat σ' bv := by
  simp only [toNat, bits_agree h hb]

theorem toInt_agree {n : Nat} {σ σ' : Asg} {bv : Bv} (h : Agree n σ σ')
    (hb : HasBelow.below n bv) : toInt σ bv = toInt σ' bv := by
  simp only [toInt, bits_agree h hb]

@[simp] theorem bits_nil (σ : Asg) : bits σ [] = [] := rfl
@[simp] theorem bits_cons (σ : Asg) (l : Lit) (bv : Bv) :
    bits σ (l :: bv) = l.eval σ :: bits σ bv := rfl
@[simp] theorem bits_append (σ : Asg) (a b : Bv) : bits σ (a ++ b) = bits σ a ++ bits σ b := by
  simp [bits]
@[simp] theorem length_bits (σ : Asg) (bv : Bv) : (bits σ bv).length = bv.length := by
  simp [bits]

@[simp] theorem val_nil : val [] = 0 := rfl
@[simp] theorem val_cons (b : Bool) (bs : List Bool) : val (b :: bs) = b.toNat + 2 * val bs := rfl

@[simp] theorem toNat_nil (σ : Asg) : toNat σ [] = 0 := rfl
@[simp] theorem toNat_cons (σ : Asg) (l : Lit) (bv : Bv) :
    toNat σ (l :: bv) = (l.eval σ).toNat + 2 * toNat σ bv := rfl

theorem val_append (xs ys : List Bool) :
    val (xs ++ ys) = val xs + 2 ^ xs.length * val ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.pow_succ]; rw [Nat.mul_add]; ac_rfl

theorem toNat_append (σ : Asg) (a b : Bv) :
    toNat σ (a ++ b) = toNat σ a + 2 ^ a.length * toNat σ b := by
  simp [toNat, val_append]

theorem Bool.toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem val_lt (bs : List Bool) : val bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp [Nat.pow_succ]
    have := Bool.toNat_le_one b
    omega

theorem toNat_lt (σ : Asg) (bv : Bv) : toNat σ bv < 2 ^ bv.length := by
  have := val_lt (bits σ bv); simpa [toNat] using this

/-- Bits are determined by their value and length. -/
theorem val_inj : ∀ {xs ys : List Bool}, xs.length = ys.length → val xs = val ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, hv => by
    have hl' : xs.length = ys.length := by simpa using hl
    have hv' : x.toNat + 2 * val xs = y.toNat + 2 * val ys := hv
    have hx : x = y := by
      cases x <;> cases y <;> simp at hv' ⊢ <;> omega
    subst hx
    have : val xs = val ys := by omega
    rw [val_inj hl' this]

/-! ## `Encodes` -/

namespace Encodes

variable {P : PropIface}

/-- Sequential composition: run the first encoding, then the second in the
state the first leaves, and report `out`, which may be built from both
results. -/
theorem seq {α β γ : Type} [HasBelow α] [HasBelow β] [HasBelow γ] {s : P.St}
    {r₁ : α × P.St} {r₂ : β × P.St} {out : γ} {Q₁ Q₂ Q : Asg → Prop}
    {R₁ : Asg → α → Prop} {R₂ : Asg → β → Prop} {R : Asg → γ → Prop}
    (h₁ : Encodes P s r₁ Q₁ R₁) (h₂ : Encodes P r₁.2 r₂ Q₂ R₂)
    (hout : HasBelow.below (P.next r₂.2) out)
    (hQ : InputOnly (P.next s) Q)
    (hQ₁ : ∀ σ, Q σ → Q₁ σ)
    (hQ₂ : ∀ σ, Q σ → R₁ σ r₁.1 → Q₂ σ)
    (hR : ∀ σ, Q₁ σ → R₁ σ r₁.1 → Q₂ σ → R₂ σ r₂.1 → Q σ ∧ R σ out) :
    Encodes P s (out, r₂.2) Q R where
  next_le := Nat.le_trans h₁.next_le h₂.next_le
  below := hout
  isLocal := fun hl => h₂.isLocal (h₁.isLocal hl)
  sound := by
    intro σ hσ
    obtain ⟨h1, hq2, hr2⟩ := h₂.sound σ hσ
    obtain ⟨h0, hq1, hr1⟩ := h₁.sound σ h1
    exact ⟨h0, hR σ hq1 hr1 hq2 hr2⟩
  ext := by
    intro hl σ hσ hq
    obtain ⟨σ₁, ha₁, hs₁⟩ := h₁.ext hl σ hσ (hQ₁ σ hq)
    obtain ⟨_, _, hr1⟩ := h₁.sound σ₁ hs₁
    have hq' : Q σ₁ := hQ σ σ₁ ha₁ hq
    obtain ⟨σ₂, ha₂, hs₂⟩ := h₂.ext (h₁.isLocal hl) σ₁ hs₁ (hQ₂ σ₁ hq' hr1)
    exact ⟨σ₂, ha₁.trans (ha₂.mono h₁.next_le), hs₂⟩

/-- Sequential composition when neither part assumes anything. -/
theorem seq' {α β γ : Type} [HasBelow α] [HasBelow β] [HasBelow γ] {s : P.St}
    {r₁ : α × P.St} {r₂ : β × P.St} {out : γ} {R₁ : Asg → α → Prop}
    {R₂ : Asg → β → Prop} {R : Asg → γ → Prop}
    (h₁ : Encodes P s r₁ (fun _ => True) R₁) (h₂ : Encodes P r₁.2 r₂ (fun _ => True) R₂)
    (hout : HasBelow.below (P.next r₂.2) out)
    (hR : ∀ σ, R₁ σ r₁.1 → R₂ σ r₂.1 → R σ out) :
    Encodes P s (out, r₂.2) (fun _ => True) R :=
  seq h₁ h₂ hout (fun _ _ _ h => h) (fun _ h => h) (fun _ _ _ => trivial)
    (fun σ _ h1 _ h2 => ⟨trivial, hR σ h1 h2⟩)

/-- `seq'`, reporting the second result. -/
theorem seq'' {α β : Type} [HasBelow α] [HasBelow β] {s : P.St}
    {r₁ : α × P.St} {r₂ : β × P.St} {R₁ : Asg → α → Prop}
    {R₂ : Asg → β → Prop} {R : Asg → β → Prop}
    (h₁ : Encodes P s r₁ (fun _ => True) R₁) (h₂ : Encodes P r₁.2 r₂ (fun _ => True) R₂)
    (hR : ∀ σ, R₁ σ r₁.1 → R₂ σ r₂.1 → R σ r₂.1) :
    Encodes P s r₂ (fun _ => True) R :=
  seq' (out := r₂.1) h₁ h₂ h₂.below hR

/-- Weakening of the relation, and replacing the assumption by an equivalent
one. -/
theorem weaken {α : Type} [HasBelow α] {s : P.St} {r : α × P.St}
    {Q Q' : Asg → Prop} {R R' : Asg → α → Prop}
    (h : Encodes P s r Q R) (hQ : ∀ σ, Q' σ → Q σ)
    (hR : ∀ σ, Q σ → R σ r.1 → Q' σ ∧ R' σ r.1) : Encodes P s r Q' R' where
  next_le := h.next_le
  below := h.below
  isLocal := h.isLocal
  sound := fun σ hσ =>
    let ⟨h0, hq, hr⟩ := h.sound σ hσ
    ⟨h0, hR σ hq hr⟩
  ext := fun hl σ hσ hq => h.ext hl σ hσ (hQ σ hq)

/-- Weakening of the relation only. -/
theorem mono {α : Type} [HasBelow α] {s : P.St} {r : α × P.St}
    {Q : Asg → Prop} {R R' : Asg → α → Prop}
    (h : Encodes P s r Q R) (hR : ∀ σ, Q σ → R σ r.1 → R' σ r.1) : Encodes P s r Q R' :=
  h.weaken (fun _ h => h) (fun σ hq hr => ⟨hq, hR σ hq hr⟩)

/-- Sequential composition in continuation style: after the first
encoding, the rest may assume what the first one established.  This is the
rule most proofs use: `refine Encodes.bind h₁ fun l₁ b₁ => ?_` leaves the
rest of the computation as the goal. -/
theorem bindQ {α β : Type} [HasBelow α] [HasBelow β] {s : P.St}
    {r₁ : α × P.St} {r : β × P.St} {Q₁ Q₂ Q : Asg → Prop}
    {R₁ : Asg → α → Prop} {R : Asg → β → Prop}
    (h₁ : Encodes P s r₁ Q₁ R₁)
    (hQ : InputOnly (P.next s) Q)
    (hQ₁ : ∀ σ, Q σ → Q₁ σ)
    (hsQ : ∀ σ, Q₁ σ → R₁ σ r₁.1 → Q₂ σ → Q σ)
    (heQ : ∀ σ, Q σ → R₁ σ r₁.1 → Q₂ σ)
    (h₂ : P.next s ≤ P.next r₁.2 → HasBelow.below (P.next r₁.2) r₁.1 →
      Encodes P r₁.2 r Q₂ (fun σ o => Q₁ σ → R₁ σ r₁.1 → R σ o)) :
    Encodes P s r Q R := by
  have h₂ := h₂ h₁.next_le h₁.below
  exact (seq (out := r.1) h₁ h₂ h₂.below hQ hQ₁ (fun σ hq hr => heQ σ hq hr)
    (fun σ hq1 hr1 hq2 hr2 => ⟨hsQ σ hq1 hr1 hq2, hr2 hq1 hr1⟩))

/-- `bindQ` when nothing is assumed. -/
theorem bind {α β : Type} [HasBelow α] [HasBelow β] {s : P.St}
    {r₁ : α × P.St} {r : β × P.St} {R₁ : Asg → α → Prop} {R : Asg → β → Prop}
    (h₁ : Encodes P s r₁ (fun _ => True) R₁)
    (h₂ : P.next s ≤ P.next r₁.2 → HasBelow.below (P.next r₁.2) r₁.1 →
      Encodes P r₁.2 r (fun _ => True) (fun σ o => R₁ σ r₁.1 → R σ o)) :
    Encodes P s r (fun _ => True) R :=
  (bindQ h₁ (fun _ _ _ h => h) (fun _ h => h) (fun _ _ _ _ => trivial)
    (fun _ _ _ => trivial) fun l b => (h₂ l b).mono fun _ _ h _ => h)

/-- A computation that does not touch the solver. -/
theorem pure {α : Type} [HasBelow α] {s : P.St} {a : α} {R : Asg → α → Prop}
    (hb : HasBelow.below (P.next s) a) (hR : ∀ σ, R σ a) :
    Encodes P s (a, s) (fun _ => True) R where
  next_le := Nat.le_refl _
  below := hb
  isLocal := id
  sound := fun σ hσ => ⟨hσ, trivial, hR σ⟩
  ext := fun _ σ hσ _ => ⟨σ, Agree.refl _ _, hσ⟩

/-- Reporting something computed from the result. -/
theorem post {α β : Type} [HasBelow α] [HasBelow β] {s : P.St} {r : α × P.St}
    {out : β} {Q : Asg → Prop} {R : Asg → α → Prop} {R' : Asg → β → Prop}
    (h : Encodes P s r Q R) (hb : HasBelow.below (P.next r.2) out)
    (hR : ∀ σ, Q σ → R σ r.1 → R' σ out) : Encodes P s (out, r.2) Q R' where
  next_le := h.next_le
  below := hb
  isLocal := h.isLocal
  sound := fun σ hσ =>
    let ⟨h0, hq, hr⟩ := h.sound σ hσ
    ⟨h0, hq, hR σ hq hr⟩
  ext := h.ext

theorem ofGate {s : P.St} {r : Lit × P.St} {f : Asg → Bool}
    (h : GateLaw P.next P.sat s r f) :
    Encodes P s r (fun _ => True) (fun σ o => o.eval σ = f σ) where
  next_le := h.next_le
  below := h.below
  isLocal := h.isLocal
  sound := fun σ hσ => let ⟨h0, h1⟩ := h.sound σ hσ; ⟨h0, trivial, h1⟩
  ext := fun hl σ hσ _ => h.ext hl σ hσ

end Encodes

/-! ## The primitive operations of `propt` -/

namespace PropIface

variable (P : PropIface)

theorem land_enc {s : P.St} {a b : Lit} (ha : a.Below (P.next s)) (hb : b.Below (P.next s)) :
    Encodes P s (P.land a b s) (fun _ => True)
      (fun σ o => o.eval σ = (a.eval σ && b.eval σ)) :=
  Encodes.ofGate (P.land_law s a b ha hb)

theorem lor_enc {s : P.St} {a b : Lit} (ha : a.Below (P.next s)) (hb : b.Below (P.next s)) :
    Encodes P s (P.lor a b s) (fun _ => True)
      (fun σ o => o.eval σ = (a.eval σ || b.eval σ)) :=
  Encodes.ofGate (P.lor_law s a b ha hb)

theorem lxor_enc {s : P.St} {a b : Lit} (ha : a.Below (P.next s)) (hb : b.Below (P.next s)) :
    Encodes P s (P.lxor a b s) (fun _ => True)
      (fun σ o => o.eval σ = xor (a.eval σ) (b.eval σ)) :=
  Encodes.ofGate (P.lxor_law s a b ha hb)

theorem lequal_enc {s : P.St} {a b : Lit} (ha : a.Below (P.next s)) (hb : b.Below (P.next s)) :
    Encodes P s (P.lequal a b s) (fun _ => True)
      (fun σ o => o.eval σ = (a.eval σ == b.eval σ)) :=
  Encodes.ofGate (P.lequal_law s a b ha hb)

theorem limplies_enc {s : P.St} {a b : Lit} (ha : a.Below (P.next s))
    (hb : b.Below (P.next s)) :
    Encodes P s (P.limplies a b s) (fun _ => True)
      (fun σ o => o.eval σ = (!a.eval σ || b.eval σ)) :=
  Encodes.ofGate (P.limplies_law s a b ha hb)

theorem lselect_enc {s : P.St} {a b c : Lit} (ha : a.Below (P.next s))
    (hb : b.Below (P.next s)) (hc : c.Below (P.next s)) :
    Encodes P s (P.lselect a b c s) (fun _ => True)
      (fun σ o => o.eval σ = if a.eval σ then b.eval σ else c.eval σ) :=
  Encodes.ofGate (P.lselect_law s a b c ha hb hc)

theorem landL_enc {s : P.St} {l : List Lit} (hl : HasBelow.below (P.next s) l) :
    Encodes P s (P.landL l s) (fun _ => True)
      (fun σ o => o.eval σ = l.all (Lit.eval σ)) :=
  Encodes.ofGate (P.landL_law s l hl)

theorem lorL_enc {s : P.St} {l : List Lit} (hl : HasBelow.below (P.next s) l) :
    Encodes P s (P.lorL l s) (fun _ => True)
      (fun σ o => o.eval σ = l.any (Lit.eval σ)) :=
  Encodes.ofGate (P.lorL_law s l hl)

theorem newVariable_enc (s : P.St) :
    Encodes P s (P.newVariable s) (fun _ => True) (fun _ _ => True) where
  next_le := by show P.next s ≤ P.next (P.newVar s); rw [P.newVar_next]; omega
  below := by
    show Lit.Below _ (Lit.var _ _)
    simp [newVariable, Lit.Below, P.newVar_next]
  isLocal := by
    intro hl σ σ' ha
    show P.sat (P.newVar s) σ ↔ P.sat (P.newVar s) σ'
    rw [P.newVar_sat, P.newVar_sat]
    have hle : P.next s ≤ P.next (P.newVar s) := by rw [P.newVar_next]; omega
    exact hl σ σ' (ha.mono hle)
  sound := fun σ hσ => ⟨(P.newVar_sat s σ).mp hσ, trivial, trivial⟩
  ext := fun _ σ hσ _ => ⟨σ, Agree.refl _ _, (P.newVar_sat s σ).mpr hσ⟩

theorem clause_agree {n : Nat} {σ σ' : Asg} {c : List Lit} (h : Agree n σ σ')
    (hc : HasBelow.below n c) :
    (∃ l ∈ c, l.eval σ = true) ↔ (∃ l ∈ c, l.eval σ' = true) := by
  constructor
  · rintro ⟨l, hl, he⟩; exact ⟨l, hl, (Lit.eval_agree h (hc l hl)) ▸ he⟩
  · rintro ⟨l, hl, he⟩; exact ⟨l, hl, (Lit.eval_agree h (hc l hl)).symm ▸ he⟩

theorem lcnf_enc {s : P.St} {c : List Lit} (hc : HasBelow.below (P.next s) c) :
    Encodes P s ((), P.lcnf c s) (fun σ => ∃ l ∈ c, l.eval σ = true) (fun _ _ => True) where
  next_le := by simp [P.lcnf_next]
  below := trivial
  isLocal := by
    intro hl σ σ' ha
    simp only [P.lcnf_sat]
    rw [P.lcnf_next] at ha
    rw [hl σ σ' ha, clause_agree ha hc]
  sound := fun σ hσ => let ⟨h0, h1⟩ := (P.lcnf_sat c s σ).mp hσ; ⟨h0, h1, trivial⟩
  ext := fun _ σ hσ hq => ⟨σ, Agree.refl _ _, (P.lcnf_sat c s σ).mpr ⟨hσ, hq⟩⟩

theorem lsetTo_enc {s : P.St} {l : Lit} (b : Bool) (hl : l.Below (P.next s)) :
    Encodes P s ((), P.lsetTo l b s) (fun σ => l.eval σ = b) (fun _ _ => True) where
  next_le := by simp [P.lsetTo_next]
  below := trivial
  isLocal := by
    intro hloc σ σ' ha
    simp only [P.lsetTo_sat]
    rw [P.lsetTo_next] at ha
    rw [hloc σ σ' ha, Lit.eval_agree ha hl]
  sound := fun σ hσ => let ⟨h0, h1⟩ := (P.lsetTo_sat l b s σ).mp hσ; ⟨h0, h1, trivial⟩
  ext := fun _ σ hσ hq => ⟨σ, Agree.refl _ _, (P.lsetTo_sat l b s σ).mpr ⟨hσ, hq⟩⟩

theorem setEqual_enc {s : P.St} {a b : Lit} (ha : a.Below (P.next s))
    (hb : b.Below (P.next s)) :
    Encodes P s ((), P.setEqual a b s) (fun σ => a.eval σ = b.eval σ) (fun _ _ => True) where
  next_le := by simp [P.setEqual_next]
  below := trivial
  isLocal := by
    intro hloc σ σ' h
    simp only [P.setEqual_sat]
    rw [P.setEqual_next] at h
    rw [hloc σ σ' h, Lit.eval_agree h ha, Lit.eval_agree h hb]
  sound := fun σ hσ => let ⟨h0, h1⟩ := (P.setEqual_sat a b s σ).mp hσ; ⟨h0, h1, trivial⟩
  ext := fun _ σ hσ hq => ⟨σ, Agree.refl _ _, (P.setEqual_sat a b s σ).mpr ⟨hσ, hq⟩⟩

end PropIface

end Flattening
