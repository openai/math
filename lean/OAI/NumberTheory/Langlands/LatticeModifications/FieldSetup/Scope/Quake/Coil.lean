module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Braid
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow

/-!
# Equivariance of braid transport in the marking
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {q r : l.Quake} {s t : Bool} {i : S.Leg} {x : q.String s} {y : r.String t}

lemma Ident.shift (h : Ident x y) (j : l.J) :
    Ident (q.shift j x) (r.shift j y) where
  lat i k e := by rw [shift_lat,shift_lat,h.lat _ _ e]
  aux := h.aux

lemma inlet_shift (j : l.J) (x : q.String s) (i) :
    inlet (q.shift j x) i = l.field.gauge j • inlet x i := rfl

lemma outlet_shift (j : l.J) (x : q.String s) (i) :
    outlet (q.shift j x) i = l.field.gauge j • outlet x i := rfl

lemma Rolls.shift (h : Rolls i x y) (j : l.J) :
    Rolls i (q.shift j x) (r.shift j y) := by
  have e : (q.tags s).F (l.field.gauge j) = l.field.gauge j := l.field.gauge_fixed j
  constructor
  · rw [inlet_shift,inlet_shift,Tags.twist_smul,e,h.prev_i]
  · rw [outlet_shift,outlet_shift,Tags.twist_smul,e,h.post_i]
  · intro k hk
    rw [inlet_shift,inlet_shift,h.prev_leg k hk]
  · intro k hk
    rw [outlet_shift,outlet_shift,h.post_leg k hk]
  · exact h.aux

lemma Same.shift (h : Same q s r t) (j : l.J) (x : q.String s) :
    h.equiv (q.shift j x) = r.shift j (h.equiv x) :=
  (h.ident_equiv _).unique ((h.ident_equiv _).shift j)

lemma Rotate.shift (h : Rotate i q s r t) (j : l.J) (x : q.String s) :
    h.equiv (q.shift j x) = r.shift j (h.equiv x) :=
  (h.rolls_equiv _).unique ((h.rolls_equiv _).shift j)

lemma Complete.shift (h : Complete q) (s t) (j : l.J) (x : q.String s) :
    h.through s t (q.shift j x) = q.shift j (h.through s t x) := by
  obtain ⟨y,e,_⟩ := h.pairing s t x
  let z : q.Pair := ⟨fun s => q.shift j (y.string s), y.label, y.compat.shift j⟩
  rw [← e,h.through_eq]
  exact h.through_eq s t z

variable {f : q.String s ≃ r.String t} {c : ℝ} {n : ℕ}

lemma Strand.shift (h : Strand c f) (j : l.J) (x : q.String s) :
    f (q.shift j x) = r.shift j (f x) := by
  cases h with
  | same h => exact h.shift ..
  | forward h => exact h.shift ..
  | backward h =>
      apply h.equiv.injective
      rw [h.shift,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  | cross _ hc => exact hc.shift ..

lemma Braid.shift (h : Braid c n f) (j : l.J) (x : q.String s) :
    f (q.shift j x) = r.shift j (f x) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [Equiv.trans_apply,h.shift,ih];rfl
