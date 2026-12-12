module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ModeSection

/-!
# Gate algebra for rectangular Taylor gates

*Arithmetic estimates* H.4/K.3 and *p-adic Schanuel* §9. Proof side (not TR).

Reuses Shared.JetMat; cf. also e.g. OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets (additive
square analogue of `weave`, called `leg`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open Matrix PowerSeries
open scoped Kronecker

variable {U V R S : Type*} [CommRing R] [CommRing S]

section onModes

variable {K L N : Type*}

lemma onModes_one (U : Type*) [DecidableEq U] [DecidableEq K] :
    onModes U (1 : Matrix K K R) = 1 :=
  one_kronecker_one

lemma onModes_mul (U : Type*) [DecidableEq U] [Fintype U] [Fintype L]
    (A : Matrix K L R) (B : Matrix L N R) :
    onModes U A * onModes U B = onModes U (A * B) := by
  rw [onModes, onModes, ← mul_kronecker_mul, mul_one]
  rfl

lemma onModes_move [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    (A : Matrix U V R) (B : Matrix K L R) :
    onModes U B * (A ⊗ₖ 1) = (A ⊗ₖ 1) * onModes V B := by
  simp [onModes, ← mul_kronecker_mul]

lemma onModes_map [DecidableEq U] (φ : R →+* S) (A : Matrix K L R) :
    onModes U (A.map φ) = (onModes U A).map φ := by
  ext
  simp [onModes, one_apply, apply_ite φ]

end onModes

lemma stretch_one (d : ℕ) : stretch d (1 : R) = 1 := by
  simp [stretch]

lemma stretch_mul (d : ℕ) (s t : R) :
    stretch d s * stretch d t = stretch d (s * t) := by
  simp [stretch, diagonal_mul_diagonal, mul_pow]

lemma stretch_map (φ : R →+* S) (d : ℕ) (s : R) :
    stretch d (φ s) = (stretch d s).map φ := by
  simp [stretch]

lemma translateMat_mul_stretch (m d : ℕ) (s δ : R) :
    translateMat m d δ * stretch d s = stretch m s * translateMat m d (s * δ) := by
  ext i j
  simp only [stretch, mul_diagonal, diagonal_mul, translateMat_apply]
  by_cases h : i.val ≤ j.val
  · rw [mul_pow]
    conv_lhs => rhs; arg 2; rw [← Nat.sub_add_cancel h]
    rw [pow_add]
    ring
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]

lemma turn_one (m d : ℕ) (δ : R) :
    turn m d δ 1 = translateMat m d δ := by
  rw [turn, stretch_one, Matrix.one_mul]

lemma turn_mul {n m d : ℕ} (h : d ≤ m) (δ t δ' t' : R) :
    turn n m δ t * turn m d δ' t' = turn n d (t' * δ + δ') (t * t') := by
  unfold turn
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (translateMat _ _ _), translateMat_mul_stretch,
    Matrix.mul_assoc (stretch _ t'), translateMat_mul h, ← Matrix.mul_assoc, stretch_mul]

lemma turn_map (φ : R →+* S) (m d : ℕ) (δ t : R) :
    turn m d (φ δ) (φ t) = (turn m d δ t).map φ := by
  rw [turn, turn, stretch_map, translateMat_map, Matrix.map_mul]

variable [Fintype V] [DecidableEq V]

lemma weave_map (φ : R →+* S) (d m : ℕ) (δ t : R)
    (A : Matrix V U R⟦X⟧) (B : Matrix U V R⟦X⟧) :
    weave d m (φ δ) (φ t) (A.map (PowerSeries.map φ)) (B.map (PowerSeries.map φ)) =
      (weave d m δ t A B).map φ := by
  simp only [weave, jetMat_map, turn_map, onModes_map, Matrix.map_mul]

variable [Fintype U] [DecidableEq U]

omit [Fintype U] in
lemma weave_self (d : ℕ) {A : Matrix V U R⟦X⟧} {B : Matrix U V R⟦X⟧} (h : B * A = 1) :
    weave d d 0 1 A B = 1 := by
  rw [weave, turn_one, translateMat_zero, onModes_one, Matrix.mul_one, ← jetMat_mul, h, jetMat_one]

omit [DecidableEq U] in
lemma weave_mul {n m d : ℕ} (h : d ≤ m) (δ t δ' t' : R)
    {A : Matrix V U R⟦X⟧} (B : Matrix U V R⟦X⟧)
    (A' : Matrix V U R⟦X⟧) {B' : Matrix U V R⟦X⟧} (h' : A * B' = 1) :
    weave m n δ t A B * weave d m δ' t' A' B' =
      weave d n (t' * δ + δ') (t * t') A' B := by
  simp only [weave, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (jetMat m A), ← jetMat_mul, h', jetMat_one, Matrix.one_mul,
    ← Matrix.mul_assoc (onModes V _), onModes_mul, turn_mul h]

lemma gate_eq (d m : ℕ) (δ : R) (A : Matrix V U R⟦X⟧) (B : Matrix U V R⟦X⟧) :
    gate d m δ A B = onModes U (translateMat d m (-δ)) * weave d m δ 1 A B := by
  rw [gate, weave, turn_one, Matrix.mul_assoc (jetMat _ _)]
  rfl

lemma gate_map (φ : R →+* S) (d m : ℕ) (δ : R)
    (A : Matrix V U R⟦X⟧) (B : Matrix U V R⟦X⟧) :
    gate d m (φ δ) (A.map (PowerSeries.map φ)) (B.map (PowerSeries.map φ)) =
      (gate d m δ A B).map φ := by
  rw [gate_eq, gate_eq, ← map_neg, ← map_one φ, weave_map, translateMat_map, onModes_map,
    Matrix.map_mul]

omit [Fintype U] [DecidableEq U] in
lemma weave_const (d m : ℕ) (δ t : R) (A : Matrix V U R) (B : Matrix U V R) :
    weave d m δ t (A.map C) (B.map C) = (B * A) ⊗ₖ turn m d δ t := by
  simp only [weave, jetMat_C, onModes, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

lemma gate_const {d m : ℕ} (h : d ≤ m) (δ : R) (A : Matrix V U R) (B : Matrix U V R) :
    gate d m δ (A.map C) (B.map C) = (B * A) ⊗ₖ 1 := by
  rw [gate_eq, weave_const, turn_one, onModes, ← mul_kronecker_mul, Matrix.one_mul,
    translateMat_mul h, neg_add_cancel, translateMat_zero]

variable {U₂ V₂ : Type*} [Fintype U₂] [Fintype V₂] [DecidableEq V₂]

omit [DecidableEq U] in
lemma weave_intertwine (d m : ℕ) (δ t : R) (P Q : Matrix U₂ U R) (H : Matrix V₂ V R)
    {A₁ : Matrix V U R⟦X⟧} {A₂ : Matrix V₂ U₂ R⟦X⟧}
    {B₁ : Matrix U V R⟦X⟧} {B₂ : Matrix U₂ V₂ R⟦X⟧}
    (hA : A₂ * P.map C = H.map C * A₁) (hB : B₂ * H.map C = Q.map C * B₁) :
    weave d m δ t A₂ B₂ * (P ⊗ₖ 1) = (Q ⊗ₖ 1) * weave d m δ t A₁ B₁ := by
  simp only [weave, Matrix.mul_assoc]
  rw [← jetMat_C d, ← jetMat_mul, hA, jetMat_mul, jetMat_C, ← Matrix.mul_assoc (onModes _ _),
    onModes_move, Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_assoc, ← jetMat_C, ← jetMat_mul,
    hB, jetMat_mul, jetMat_C, Matrix.mul_assoc]

lemma gate_intertwine [DecidableEq U₂] (d m : ℕ) (δ : R) (P Q : Matrix U₂ U R) (H : Matrix V₂ V R)
    {A₁ : Matrix V U R⟦X⟧} {A₂ : Matrix V₂ U₂ R⟦X⟧}
    {B₁ : Matrix U V R⟦X⟧} {B₂ : Matrix U₂ V₂ R⟦X⟧}
    (hA : A₂ * P.map C = H.map C * A₁) (hB : B₂ * H.map C = Q.map C * B₁) :
    gate d m δ A₂ B₂ * (P ⊗ₖ 1) = (Q ⊗ₖ 1) * gate d m δ A₁ B₁ := by
  rw [gate_eq, gate_eq, Matrix.mul_assoc, weave_intertwine d m δ 1 P Q H hA hB,
    ← Matrix.mul_assoc, onModes_move, Matrix.mul_assoc]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
