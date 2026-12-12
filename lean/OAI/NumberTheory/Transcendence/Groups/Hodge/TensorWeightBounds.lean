module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
public import OAI.NumberTheory.Transcendence.Groups.ClassNumber.TensorWeights
import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
import OAI.NumberTheory.Transcendence.Groups.Representation.Weight

/-!
# Tensor weight bounds

The absolute value of every tensor weight is bounded by the tensor
length times the original weight bound. For a twisted Hodge action,
the deviation of the degree from the twist has the same bound.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix ClassNumber

variable {n : Type} [DecidableEq n] [Fintype n]

section Eigenbasis

variable {hod : HT → GL n ℂ}

/-- The two torus exponents for a weight and a Hodge degree. -/
def hodgeDegrees (wt d : n → ℕ) (i : n) : ℤ × ℤ :=
  (-(d i : ℤ), -(wt i : ℤ) + (d i : ℤ))

/-- The basis splits the torus action with the given labels.
The columns are eigenvectors. -/
def IsHodgeEigenbasis (hod : HT → GL n ℂ) (wt d : n → ℕ) (f : GL n ℂ) : Prop :=
  ∀ i, f.val.col i ∈ hodgeSpace hod (hodgeDegrees wt d i)

namespace IsHodgeEigenbasis

variable {wt d : n → ℕ} {f : GL n ℂ}

theorem iff_action :
    IsHodgeEigenbasis hod wt d f ↔ ∀ t,
      (hod t).val * f.val = f.val * diagonal (fun i => hodgeChar (hodgeDegrees wt d i) t) := by
  simp only [IsHodgeEigenbasis, mem_hodgeSpace]
  constructor
  · intro h t
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (h j t) i
  · intro h i t
    funext j
    change ((hod t).val * f.val) j i = _
    rw [h, mul_diagonal, mul_comm]
    rfl

variable (s : IsHodgeEigenbasis hod wt d f)

include s

theorem action (t : HT) :
    (hod t).val * f.val = f.val * diagonal (fun i => hodgeChar (hodgeDegrees wt d i) t) :=
  iff_action.mp s t

end IsHodgeEigenbasis

end Eigenbasis

/-- Tensor length, taking the maximum across a direct sum. -/
def TensorExpr.tensorLength : TensorExpr → ℕ
  | .x => 1
  | .one => 0
  | .plus e f => max (TensorExpr.tensorLength e) (TensorExpr.tensorLength f)
  | .tens e f => TensorExpr.tensorLength e + TensorExpr.tensorLength f
  | .dual e => TensorExpr.tensorLength e

lemma TensorExpr.eval_eq_one_of_tensorLength_eq_zero {R : Type} [CommRing R] {t : TensorExpr} (h : TensorExpr.tensorLength t = 0)
    (g : GL n R) : t.eval g = 1 := by
  induction t with
  | x => cases h
  | one => rfl
  | plus t s ht hs =>
    rw [TensorExpr.tensorLength] at h
    rw [TensorExpr.eval_plus, ht (by omega), hs (by omega)]
    exact map_one glSum
  | tens t s ht hs =>
    rw [TensorExpr.tensorLength] at h
    rw [TensorExpr.eval_tens, ht (by omega), hs (by omega)]
    exact map_one glTens
  | dual t ht =>
    rw [TensorExpr.tensorLength] at h
    rw [TensorExpr.eval_dual, ht h, map_one]

/-- Any (nonempty finite) index type occurs in a tensor expression of length zero. -/
lemma TensorExpr.exists_tensorLength_eq_zero_equiv (n α : Type) [DecidableEq n] [Fintype n] [Finite α] [Nonempty α] :
    ∃ t : TensorExpr, Nonempty (t.idx n ≃ α) ∧ TensorExpr.tensorLength t = 0 := by
  have aux (m : ℕ) : ∃ t : TensorExpr, Fintype.card (t.idx n) = m + 1 ∧ TensorExpr.tensorLength t = 0 := by
    induction m with
    | zero => exact ⟨.one, Fintype.card_unit, rfl⟩
    | succ m ih =>
      obtain ⟨t,h,c⟩ := ih
      refine ⟨.plus t .one, ?_, by simp [TensorExpr.tensorLength, c]⟩
      change Fintype.card (t.idx n ⊕ Unit) = _
      rw [Fintype.card_sum, h, Fintype.card_unit]
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨t,h,c⟩ := aux (Fintype.card α - 1)
  rw [Nat.sub_add_cancel Fintype.card_pos] at h
  exact ⟨t, ⟨Fintype.equivOfCardEq h⟩, c⟩

/-- A width bound in all tensor expressions `e`. -/
structure TensorWeightBounds (hod : HT → GL n ℂ) (wt : n → ℤ) (W : ℕ) : Prop where
  weight (e) (j) : (weight e j wt).natAbs ≤ TensorExpr.tensorLength e * W
  degree (e : TensorExpr) (q : ℕ) {c d g}
      (split : IsHodgeEigenbasis (fun t => ((t.1 * t.2)⁻¹ ^ q) • e.eval (hod t)) c d g)
      (j) : ((d j : ℤ) - q).natAbs ≤ TensorExpr.tensorLength e * W

public lemma natAbs_tensorWeight_le_tensorLength {w : n → ℤ} {W : ℕ}
    (h : ∀ i, (w i).natAbs ≤ W)
    (e : TensorExpr) (i) : (weight e i w).natAbs ≤ TensorExpr.tensorLength e * W := by
  induction e with
  | x => rw [TensorExpr.tensorLength, one_mul]; exact h i
  | one => exact Nat.zero_le _
  | plus e f he hf =>
    rw [TensorExpr.tensorLength]
    rcases i with i|i
    · exact (he i).trans (Nat.mul_le_mul_right _ (le_max_left ..))
    · exact (hf i).trans (Nat.mul_le_mul_right _ (le_max_right ..))
  | tens e f he hf =>
    rw [TensorExpr.tensorLength, add_mul]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (he i.1) (hf i.2))
  | dual e he =>
    rw [TensorExpr.tensorLength]
    simpa only [show weight _ i w = -weight e i w from rfl, Int.natAbs_neg] using he i

private lemma exists_degree_sub_eq_neg_weight (w : n → ℤ) (b : GL n ℂ) {q : ℕ} {c d : n → ℕ} {g : GL n ℂ}
    {hod : HT → GL n ℂ} (s : IsHodgeEigenbasis hod c d g)
    (h : ∀ t, hod (t,1) = (t⁻¹ ^ q) • weightedBasisHom w b t)
    (j) : ∃ i, (d j : ℤ) - q = -w i := by
  let A := b⁻¹ * g
  have ex : ∃ i, A.val i j ≠ 0 := by
    by_contra! he
    have : (A⁻¹.val * A.val) j j = 0 := by simp [Matrix.mul_apply, he]
    rw [Units.inv_mul, Matrix.one_apply_eq] at this
    exact one_ne_zero this
  obtain ⟨i, ne⟩ := ex
  have aux (t : ℂˣ) :
      t ^ (- (q : ℤ) + w i) = t ^ (- (d j : ℤ)) := by
    have e := s.action (t,1)
    rw [h, weightedBasisHom_apply] at e
    have e' := congrArg (fun M => (b⁻¹.val * M) i j) e
    simp only [Units.val_smul, Units.val_mul, smul_mul_assoc, mul_smul_comm] at e'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      Matrix.mul_assoc, weightDiag_val, Matrix.smul_apply, diagonal_mul,
      ← Matrix.mul_assoc, mul_diagonal] at e'
    rw [mul_comm _ (hodgeChar _ _)] at e'
    rw [_root_.zpow_add, _root_.zpow_neg, _root_.zpow_natCast, ← _root_.inv_pow]
    apply Units.ext
    apply mul_right_cancel₀ ne
    rw [Units.val_mul, _root_.mul_assoc]
    simpa [hodgeChar_apply, hodgeDegrees, A, Units.smul_def] using e'
  have e : - (q : ℤ) + w i = - (d j : ℤ) :=
    zpowGroupHom_injective (MonoidHom.ext aux)
  exact ⟨i, by omega⟩

/-- Every mixed Hodge action admits a uniform tensor weight bound. -/
public lemma exists_tensorWeightBounds {X : RSys ⊤ HT n} (h : X.IsMHS id) (wt : n → ℤ) :
    ∃ W, TensorWeightBounds X.T wt W := by
  obtain ⟨w,b,hb⟩ := h.exhausts.exists_basis
  obtain ⟨W,hW⟩ : ∃ W, ∀ i, max (wt i).natAbs (w i).natAbs ≤ W :=
    ⟨_, fun i => Finset.le_sup (f := fun i => max (wt i).natAbs (w i).natAbs)
      (Finset.mem_univ i)⟩
  refine ⟨W, natAbs_tensorWeight_le_tensorLength (fun i => (max_le_iff.mp (hW i)).1), ?_⟩
  intro e q c d g split j
  obtain ⟨i, eq⟩ := exists_degree_sub_eq_neg_weight ((fun i => weight e i w)) (e.eval b) (q := q) split (by
    intro t
    have : X.T (t,1) = weightedBasisHom w b t := hb t
    simp only [mul_one, this, weightedBasisHom_apply, map_mul, map_inv, eval_weightDiag]) j
  rw [eq, Int.natAbs_neg]
  exact natAbs_tensorWeight_le_tensorLength (fun k => (max_le_iff.mp (hW k)).2) e i

end OAI.NumberTheory.Transcendence.Groups
