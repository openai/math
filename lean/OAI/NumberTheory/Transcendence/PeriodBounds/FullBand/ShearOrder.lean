module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitArithmetic
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.LinearSymmetry

/-!
# Reading order with a shear

An integral block shear. For *Arithmetic estimates* §E8 and *p-adic Schanuel*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates Matrix
open scoped Alphabet

section

variable (I : Type) [DecidableEq I] {R : Type} [CommRing R]

def blockLower (z : R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks 1 0 (z • 1) 1

lemma blockLower_zero : blockLower I (0 : R) = 1 := by simp [blockLower]

variable [Fintype I]

lemma det_blockLower (z : R) : (blockLower I z).det = 1 := by simp [blockLower]

lemma isUnit_blockLower (z : R) : IsUnit (blockLower I z) := by
  simp [isUnit_iff_isUnit_det, det_blockLower]

lemma blockLower_add (z w : R) :
    blockLower I (z + w) = blockLower I z * blockLower I w := by
  simp [blockLower, fromBlocks_multiply, add_smul]

lemma inv_blockLower (z : R) :
    (blockLower I z)⁻¹ = blockLower I (-z) :=
  inv_eq_right_inv (by rw [← blockLower_add, add_neg_cancel, blockLower_zero])

end

variable [Digit] {α : Type} {B : Batch α} {t : Therm}

namespace FullBand

section

variable [Arena.Facts] {X Y : α → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

private lemma shearTest
    (e : ∀ i, Y i ≃ X i × X i) (g : ∀ i, Y i ≃ Y i)
    (he : B.QuasiAdditiveEquiv e) (hg : B.QuasiAdditiveEquiv g)
    (eq : ∀ i y, e i (g i y) = shear id (e i y))
    (a b : Obj B X) :
    let c := (a.pack b).relabel (fun i => (e i).symm)
    c.D (c.relabel g) = b.D a ∧ c.length = (c.relabel g).length := by
  let s : ∀ i, X i × X i ≃ X i × X i := fun _ => shear id
  have qs : B.QuasiAdditiveEquiv s := Scale.QuasiAdditive.id.shear
  have commute :
      (fun i => (e i).symm.trans (g i)) = (fun i => (s i).trans (e i).symm) := by
    ext i x
    exact (e i).injective (by simp [eq, s])
  refine ⟨?_, (Obj.length_relabel hg _).symm⟩
  rw [← Obj.relabel_trans he.symm hg, commute, Obj.relabel_trans qs he.symm, Obj.D_relabel he.symm]
  exact Obj.D_shear Scale.QuasiAdditive.id ..

end

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Digit] in
private lemma leadDet (I : Type) [Fintype I] [DecidableEq I] :
    IsUnit (blockLower I (-1 : ℤ)).det := by simp [det_blockLower]

omit [Digit] [Fintype I] in
private lemma leadCasting :
    blockLower I (-1 : ℝ) = (blockLower I (-1 : ℤ)).map Int.cast := by
  ext (i|i) (j|j) <;> simp [blockLower, one_apply]

private lemma leadOp (R : Region) (y : Labels (R.all (I ⊕ I))) :
    R.sumLabels I I (R.aut (leadDet I) y) = shear id (R.sumLabels I I y) := by
  rw [shear_apply]
  change (I ⊕ I → Word R) at y
  change let z := (blockLower I (-1 : ℤ)).map (Int.cast : ℤ → Word R) *ᵥ (y : _ → Word R)
         (fun i => z (.inl i), fun i => z (.inr i)) =
         ((fun i => y (.inl i)), (fun i => (y (.inr i) : Word R) - y (.inl i)))
  ext <;> simp [blockLower, mulVec, dotProduct, Fintype.sum_sum_type, one_apply]
  rw [add_comm, sub_eq_add_neg]

variable [Numeric] [B.VanishingBatch]

lemma D_blockLower (a b : FullBand B t I) :
    (a.tensor b).D ((a.tensor b).act (fun _ => blockLower I (-1))) = b.D a := by
  let g : α → _ := fun _ => blockLower I (-1 : ℤ)
  let h : ∀ i, IsUnit (g i).det := fun _ => leadDet I
  rw [← B.below_eq, ← full_D, ← full_D, leadCasting, full_int _ g h, full_tensor]
  apply (shearTest _ _ (qDivision _ _ _) (Scale.QuasiAdditiveEquiv.addEquiv (fullAut g h)) _ _ _).1
  exact fun p y => leadOp (Region.radius p.2) y

lemma act_blockLower_iff (a b : FullBand B t I) :
    (a.tensor b).act (fun _ => blockLower I (-1)) = a.tensor b ↔ b ≤ a := by
  rw [le_iff, ← D_blockLower, ← le_iff]
  refine ⟨fun h => h.ge, fun h => (eq_of_length_le h ?_).symm⟩
  rw [length_act (Eventually.of_forall fun _ => isUnit_blockLower _ _)]
  simp [det_blockLower]

section

variable [StateSpace.TensorFacts] (a b : FullBand B t I) (K : α → Region)

private lemma bothBand :
    let x := (a.tensor b).onBand K
    let y := ((a.tensor b).act (fun _ => blockLower I (-1))).onBand K
    x.D y = (b.onBand K).D (a.onBand K) ∧ x.length = y.length := by
  dsimp only
  let g : α → _ := fun _ => blockLower I (-1 : ℤ)
  let h : ∀ i, IsUnit (g i).det := fun _ => leadDet I
  rw [leadCasting, onBand_int _ K g h, onBand_tensor]
  exact shearTest _ _ (Scale.QuasiAdditiveEquiv.addEquiv (fun i => (K i).sumLabels I I))
    (Scale.QuasiAdditiveEquiv.addEquiv _) (fun i => leadOp (K i)) ..

lemma onBand_blockLower_D :
    ((a.tensor b).onBand K).D (((a.tensor b).act (fun _ => blockLower I (-1))).onBand K) =
      (b.onBand K).D (a.onBand K) :=
  (bothBand ..).1

lemma onBand_blockLower_iff :
    ((a.tensor b).act (fun _ => blockLower I (-1))).onBand K = (a.tensor b).onBand K ↔
      b.onBand K ≤ a.onBand K := by
  rw [Obj.le_def, ← onBand_blockLower_D, ← Obj.le_def]
  exact ⟨fun h => h.ge, fun h => (Obj.eq_of_length_le h (bothBand ..).2.ge).symm⟩

end

private abbrev splitC (I : Type) : ((I × Bool) ⊕ (I × Bool)) ≃ (I ⊕ I) × Bool :=
  (Equiv.sumProdDistrib ..).symm

private def switched (I : Type) : ((I × Bool) ⊕ (I × Bool)) ≃ (I ⊕ I) × Bool :=
  (Equiv.sumComm ..).trans (splitC I)

omit [Fintype I] [DecidableEq I] in
private lemma ctensor_switched {I : Type} [Finite I] (a b : ComplexBand B t I) :
    a.ctensor b = (b.tensor a).reindex (switched I) := by
  apply full_injective
  rw [full_ctensor, full_reindex, full_tensor]
  conv_rhs => rw [← Obj.relabel_swap a.full b.full]
  rw [← Obj.relabel_trans (qDivision _ _ _).symm (qRelabel _ _),
    ← Obj.relabel_trans .swap ((qDivision _ _ _).symm.trans (qRelabel _ _))]
  congr 1
  funext p
  apply Equiv.symm_bijective.injective
  ext x <;> rfl

section matrices
omit [Digit] [Numeric] [Fintype I]

private lemma realify_lead :
    realify (blockLower I (-1)) =
      Matrix.reindex (splitC I) (splitC I) (blockLower _ (-1)) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  cases i <;> cases j <;> cases p <;> cases q <;>
    simp [Matrix.reindex_apply, splitC, blockLower, realify, one_apply]
  all_goals split <;> simp

private lemma realify_flipped :
    realify (blockLower I (-1)).transpose =
      Matrix.reindex (switched I) (switched I) (blockLower _ (-1)) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  cases i <;> cases j <;> cases p <;> cases q <;>
    simp [Matrix.reindex_apply, switched, splitC, blockLower, realify, one_apply, eq_comm]
  all_goals split <;> simp

end matrices

variable [StateSpace.ActBlockLaw]

section

omit [StateSpace.ActBlockLaw]

private lemma reindex_eq {P Q : Type} [Finite P] [Finite Q]
    (e : P ≃ Q) (x y : FullBand B t P) :
    x.reindex e = y.reindex e ↔ x = y := by
  rw [le_antisymm_iff, reindex_le_reindex, reindex_le_reindex, ← le_antisymm_iff]

private lemma band_eq [StateSpace.TensorFacts] {P Q : Type} [Finite P] [Finite Q]
    (e : P ≃ Q) (x y : FullBand B t P) (K) :
    (x.reindex e).onBand K = (y.reindex e).onBand K ↔ x.onBand K = y.onBand K := by
  have q : B.QuasiAdditiveEquiv (fun i => ((K i).permLabels e).toEquiv) := Scale.QuasiAdditiveEquiv.addEquiv _
  rw [onBand_reindex, onBand_reindex,
    le_antisymm_iff, Obj.relabel_le_relabel q, Obj.relabel_le_relabel q, ← le_antisymm_iff]

end

lemma label_blockLower_iff (a b : ComplexBand B t I) :
    (a.ctensor b).label (fun _ => blockLower I (-1)) = a.ctensor b ↔ b ≤ a := by
  rw [ctensor_eq, label_eq_act, realify_lead,
    act_reindex (Eventually.of_forall fun _ => isUnit_blockLower _ _),
    reindex_eq, act_blockLower_iff]

variable [StateSpace.ComplexFacts]

lemma wire_blockLower_iff (a b : ComplexBand B t I) :
    (a.ctensor b).wire (fun _ => blockLower I 1) = a.ctensor b ↔ a ≤ b := by
  rw [ctensor_switched, wire_eq_label, inv_blockLower, label_eq_act, realify_flipped,
    act_reindex (Eventually.of_forall fun _ => isUnit_blockLower _ _),
    reindex_eq, act_blockLower_iff]

variable [StateSpace.TensorFacts]

omit [StateSpace.ComplexFacts] in
lemma onBand_label_blockLower_iff (a b : ComplexBand B t I) (K) :
    ((a.ctensor b).label (fun _ => blockLower I (-1))).onBand K = (a.ctensor b).onBand K ↔
      b.onBand K ≤ a.onBand K := by
  rw [ctensor_eq, label_eq_act, realify_lead,
    act_reindex (Eventually.of_forall fun _ => isUnit_blockLower _ _),
    band_eq, onBand_blockLower_iff]

lemma onBand_wire_blockLower_iff (a b : ComplexBand B t I) (K) :
    ((a.ctensor b).wire (fun _ => blockLower I 1)).onBand K = (a.ctensor b).onBand K ↔
      a.onBand K ≤ b.onBand K := by
  rw [ctensor_switched, wire_eq_label, inv_blockLower, label_eq_act, realify_flipped,
    act_reindex (Eventually.of_forall fun _ => isUnit_blockLower _ _),
    band_eq, onBand_blockLower_iff]

end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds
