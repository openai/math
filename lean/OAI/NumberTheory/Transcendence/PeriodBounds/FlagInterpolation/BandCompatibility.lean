module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Coordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Address
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex

/-!
# Complex-family coherence at StateSpace level

 Adapting/reusing Address;
compare OAI.NumberTheory.Transcendence.Schanuel.Pad, especially pileSingle, gl_pileSingle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open Matrix

variable {I J : Type} [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

section
variable [TensorFacts]

lemma address_cfamily [Fintype I] {Ω : Type}
    (s : I × Bool → Ω) (x : I → ComplexState A t Unit) :
    address s (cfamily x) = ∏ i, address (fun p => s (i,p.2)) (x i) := by
  rw [cfamily, address_creindex, address_cpile]
  rfl

lemma cfamily_unit (x : Unit → ComplexState A t Unit) :
    cfamily x = x () := by
  apply address_injective
  rw [address_cfamily, Fintype.prod_unique]

variable [Finite I] [Finite J]

lemma cfamily_sum (x : I ⊕ J → ComplexState A t Unit) :
    cfamily x = ctensor (cfamily fun i => x (.inl i)) (cfamily fun j => x (.inr j)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply address_injective
  simp only [address_ctensor, address_cfamily, Fintype.prod_sum_type]

lemma ctensor_cfamily (x : I → ComplexState A t Unit) (y : J → ComplexState A t Unit) :
    ctensor (cfamily x) (cfamily y) = cfamily (Sum.elim x y) :=
  (cfamily_sum (Sum.elim x y)).symm

lemma creindex_cfamily (e : I ≃ J) (x : I → ComplexState A t Unit) :
    (cfamily x).creindex e = cfamily (fun j => x (e.symm j)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply address_injective
  rw [address_creindex, address_cfamily, address_cfamily]
  exact Fintype.prod_equiv e _ _ (by simp)

end

variable [Fintype I] [DecidableEq I]

omit [Fintype I] [Digit] in
private lemma reindex_z (z : I → ℂ) :
    let g := (blockDiagonal fun i => z i • (1 : Matrix Unit Unit ℂ)).submatrix Prod.swap Prod.swap
    let e := Equiv.prodPUnit I
    diagonal z = Matrix.reindex e e g := by
  ext i j
  simp [Matrix.reindex_apply, diagonal_apply, blockDiagonal_apply]

lemma wire_diagonal_cfamily [ComplexFacts] (x : I → ComplexState A t Unit)
    {z : I → ℂ} (hz : ∀ i, z i ≠ 0) :
    (cfamily x).wire (diagonal z) = cfamily fun i => (x i).wire (z i • 1) := by
  unfold cfamily
  rw [reindex_z, wire_creindex, wire_cpile]
  · simp [hz]
  · rw [← Matrix.det_reindex_self (Equiv.prodPUnit I), ← reindex_z]
    simp [hz, Finset.prod_eq_zero_iff]

lemma label_diagonal_cfamily [ComplexFacts] (x : I → ComplexState A t Unit)
    {z : I → ℂ} (hz : ∀ i, z i ≠ 0) :
    (cfamily x).label (diagonal z) = cfamily fun i => (x i).label (z i • 1) := by
  unfold cfamily
  rw [reindex_z, label_creindex, label_cpile]
  · simp [hz]
  · rw [← Matrix.det_reindex_self (Equiv.prodPUnit I), ← reindex_z]
    simp [hz, Finset.prod_eq_zero_iff]

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
