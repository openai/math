module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Movement
public import OAI.NumberTheory.Transcendence.Groups.Velocity.Weight
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ExtensionMatrix

/-!
# Velocity and movement

Infinitesimal weight gives translation velocities by any movement functional.
We use conjugation to construct an action on movements.
Also, projecting velocity to a weight is available.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n : Type}

/-- Pure infinitesimal translation matrix. -/
def infinitesimalTranslation (u : n → ℂ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  fromBlocks 0 (replicateCol _ u) 0 0

local notation "trn" => infinitesimalTranslation

lemma infinitesimalTranslation_smul (c : ℂ) (u : n → ℂ) : trn (c • u) = c • trn u := by
  ext (i|i) (j|j) <;> first | rfl | exact (mul_zero c).symm

@[simp] lemma infinitesimalTranslation_zero : trn (0 : n → ℂ) = 0 :=
  fromBlocks_zero

variable [Fintype n]

lemma infinitesimalTranslation_mul (u v : n → ℂ) : trn u * trn v = 0 := by
  simp [infinitesimalTranslation, fromBlocks_multiply]

lemma infinitesimalTranslation_mul_affMat (u : n → ℂ) (A : Matrix n n ℂ) (v : n → ℂ) :
    trn u * affMat A v = trn u := by
  simp [infinitesimalTranslation, affMat, fromBlocks_multiply]

lemma affMat_mul_infinitesimalTranslation (A : Matrix n n ℂ) (v u : n → ℂ) :
    affMat A v * trn u = trn (A *ᵥ u) := by
  simp only [infinitesimalTranslation, affMat, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero]
  rfl

variable [DecidableEq n]

lemma glTranslation_val (u : n → ℂ) : (glTranslation u).val = 1 + trn u := by
  rw [glTranslation, glAffine_val, Units.val_one, affMat, ← fromBlocks_one, infinitesimalTranslation]
  ext (i|i) (j|j)
  · exact (add_zero _).symm
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · exact (add_zero _).symm

lemma infinitesimalTranslation_conj (A : GL n ℂ) (v u : n → ℂ) :
    (glAffine A v).val * trn u * ((glAffine A v)⁻¹).val = trn (A.val *ᵥ u) := by
  rw [glAffine_inv, glAffine_val, glAffine_val, affMat_mul_infinitesimalTranslation,
    infinitesimalTranslation_mul_affMat]

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}

lemma neg_velocity_mul_inv (V : RSys K I n) (D : CDer) :
    -V.velocity D * (V.P⁻¹).val = (V.P⁻¹).val.map D := by
  have leib (A B : Matrix n n ℂ) :
      (A * B).map D = A * B.map D + A.map D * B := by
    ext i j
    simp only [map_apply, Matrix.add_apply, mul_apply, map_sum, D.leibniz, smul_eq_mul,
      Finset.sum_add_distrib, mul_comm (B _ _) (D _)]
  have h := leib (V.P⁻¹).val V.P.val
  have hz : (1 : Matrix n n ℂ).map D = 0 := by
    ext i j
    rw [map_apply, Matrix.one_apply]
    split <;> simp
  rw [Units.inv_mul, hz, ← velocity_eq] at h
  rw [neg_eq_of_add_eq_zero_right h.symm, mul_assoc, Units.mul_inv, mul_one]

variable {V : RSys K HT n} {u x : n → ℂ} {w : ℤ} {D : CDer}

lemma translation_derivative
    (hv : (V.centeredExtension u).velocity D = trn (-x)) :
    D ∘ u = x := by
  have h := ((V.centeredExtension u).neg_velocity_mul_inv D).symm
  rw [hv, centeredExtension_P_inv, glAffine_val, neg_mul,
    infinitesimalTranslation_mul_affMat] at h
  funext i
  have e : D (u i) = - -x i := congrFun (congrFun h (.inl i)) (.inr ())
  exact e.trans (neg_neg _)

lemma centered_gen_translation (i : Gen K HT) (x : n → ℂ) :
    ((V.centeredExtension u).gen i).val * trn x *
        (((V.centeredExtension u).gen i)⁻¹).val =
      trn ((V.gen i).val *ᵥ x) := by
  cases i with
  | inl t => exact infinitesimalTranslation_conj ..
  | inr σ =>
    rw [gen_inr, centeredExtension, affineExtension_jump, infinitesimalTranslation_conj]
    rfl

lemma centered_fixed (V : RSys K I n) (u : n → ℂ) (t : I) :
    ((V.centeredExtension u).T t).val *ᵥ affVec u 1 = affVec u 1 := by
  rw [centeredExtension_T, glAffine_mulVec, one_smul, add_sub_cancel]

lemma centered_wtInf (hp : V.PureWeight id w) (he : (V.centeredExtension u).Exhausts id) :
    (V.centeredExtension u).wtInf id =
      w • fromBlocks 1 (replicateCol _ (-u)) 0 0 := by
  have left (x : n → ℂ) :
      (V.centeredExtension u).wtInf id *ᵥ affVec x 0 = (w : ℂ) • affVec x 0 := by
    apply wt_inf_act he
    intro t
    rw [centeredExtension_T, glAffine_mulVec, zero_smul, add_zero,
      pureWeight_iff_mulVec.mp hp, affVec_smul, mul_zero]
  have right : (V.centeredExtension u).wtInf id *ᵥ affVec u 1 = 0 := by
    have h := wt_inf_act he (w := 0) (v := affVec u 1) (fun t => by
      rw [centered_fixed, zpow_zero, one_smul])
    rwa [Int.cast_zero, zero_smul] at h
  apply Matrix.mulVec_injective
  funext z
  obtain ⟨x,p,rfl⟩ := affVec_surj z
  have e : affVec x p = affVec (x - p • u) 0 + p • affVec u 1 := by
    rw [affVec_smul, affVec_add, sub_add_cancel, mul_one, zero_add]
  have c : replicateCol Unit (-u) *ᵥ (fun _ => p) = -(p • u) := by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  nth_rw 1 [e]
  rw [mulVec_add, left, mulVec_smul, right, smul_zero, add_zero,
    ← Int.cast_smul_eq_zsmul ℂ, smul_mulVec,
    affVec, affVec, fromBlocks_mulVec_sumElim, c, one_mulVec, zero_mulVec, zero_mulVec,
    add_zero, sub_eq_add_neg]
  rfl

open OAI.NumberTheory.Transcendence.MixedTate.Modular.Movement

lemma wtInf_move (hp : V.PureWeight id w) (he : (V.centeredExtension u).Exhausts id)
    (φ : Move) :
    ((V.centeredExtension u).wtInf id).map φ.val =
      (w : ℂ) • trn (-(ev u φ)) := by
  rw [centered_wtInf hp he, Int.cast_smul_eq_zsmul]
  ext (i|i) (j|j) <;> rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, map_zsmul] <;>
    refine congrArg (w • ·) ?_
  · change φ.val ((1 : Matrix n n ℂ) i j) = 0
    rw [Matrix.one_apply]
    split
    · exact φ.prop
    · exact map_zero _
  · exact map_neg φ.val _
  · exact map_zero _
  · exact map_zero _

lemma translation_wtAct (hp : V.PureWeight id w) (x : n → ℂ) (t : ℂˣ) :
    (V.centeredExtension u).wtAct id t (trn x) = ((t : ℂ) ^ w) • trn x := by
  rw [wtAct, centeredExtension_T, infinitesimalTranslation_conj,
    pureWeight_iff_mulVec.mp hp, infinitesimalTranslation_smul]

variable {p : Pred K HT}

/-- A derivation whose velocities are obtained by projection to weight w. -/
def IsVelocityCut (p : Pred K HT) (w : ℤ) (D : CDer) : Prop :=
  ∃ D' : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n] {X : RSys K HT n},
    p X → X.VelocityPart id w D' D

/-- Realizes movement exactly on centered extensions with kernel weight w,
and vanishes at other weights. -/
def RealizesMove (p : Pred K HT) (w : ℤ) (φ : Move) (D : CDer) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {V : RSys K HT n} {w' : ℤ} {u : n → ℂ},
    V.PureWeight id w' → p (V.centeredExtension u) →
    (V.centeredExtension u).velocity D = trn (-(if w' = w then ev u φ else 0))

lemma RealizesMove.hit {φ : Move} (h : RealizesMove p w φ D)
    (hp : V.PureWeight id w) (he : p (V.centeredExtension u)) :
    D ∘ u = ev u φ := by
  have e := h hp he
  rw [ite_eq_left rfl] at e
  exact translation_derivative e

namespace Pred.IsHGeneric

lemma realizesMove (h : p.IsHGeneric id) (hw : w ≠ 0) (φ : Move) :
    ∃ D : CDer, IsVelocityCut p w D ∧ RealizesMove p w φ D := by
  obtain ⟨D₁,h₁⟩ := h.velocity_map_weight φ.val
  obtain ⟨D,hD⟩ := h.toIsGeneric.velocity_part id w ((w : ℂ)⁻¹ • D₁)
  refine ⟨D, ⟨_, hD⟩, ?_⟩
  intro n _ _ V w' u hp he
  have e : (V.centeredExtension u).velocity ((w : ℂ)⁻¹ • D₁) =
      trn (((w : ℂ)⁻¹ * (w' : ℂ)) • -(ev u φ)) := by
    rw [map_smul, h₁ he, wtInf_move hp (h.exhausts he), smul_smul,
      infinitesimalTranslation_smul]
  rw [(hD he).of_weight w' (fun t => by rw [e, translation_wtAct hp]), e]
  split
  · subst w'
    rw [inv_mul_cancel₀ (Int.cast_ne_zero.mpr hw), one_smul]
  · rw [neg_zero, infinitesimalTranslation_zero]

lemma movement_action (h : p.IsHGeneric id) (hw : w ≠ 0) :
    ∃ a : GenAction K, ∀ {n : Type} [DecidableEq n] [Fintype n] {V : RSys K HT n} {u : n → ℂ},
      V.PureWeight id w → p (V.centeredExtension u) → Allows a V u := by
  choose D _ hD using h.realizesMove hw
  choose E hE using fun i φ => h.toIsGeneric.velocity_conj_gen i (D φ)
  refine ⟨fun i φ => ⟨(E i φ).toLinearMap, (E i φ).map_one_eq_zero⟩, ?_⟩
  intro n _ _ V u hp he i φ
  change (E i φ : ℂ → ℂ) ∘ u = _
  apply translation_derivative (V := V)
  rw [hE i φ he, hD φ hp he, ite_eq_left rfl, centered_gen_translation, mulVec_neg]

end Pred.IsHGeneric

end RSys

end OAI.NumberTheory.Transcendence.Groups
