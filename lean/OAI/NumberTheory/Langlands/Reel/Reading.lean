module

public import OAI.NumberTheory.Langlands.Reel.Stage
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.Geometry.Langlands.Basis

/-!
# Basis chosen by readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open Geometry.Langlands
open LinearMap Module

variable {k G : Type} [NormedField k]
  {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]


def UnitBox {I J : Type} (M : Matrix I J k) : Prop :=
  ∀ i j, ‖M i j‖ ≤ 1

theorem reading_basis [TopologicalSpace G] [CompactSpace G] (o : G → Y →ₗ[k] X)
    (c : ∀ (y : Y) (f : X →ₗ[k] k), Continuous (fun g => f (o g y)))
    (s : ∀ y, (∀ g, o g y = 0) → y = 0)
    (x : Basis I k X) (b : Basis J k Y) :
    ∃ y : Basis J k Y, (∀ g, UnitBox (toMatrix y x (o g))) ∧
      Stage.Detect (fun g => toMatrix y x (o g)) := by
  have := Finite.of_basis b
  let row (i : I) (g : G) : Dual k Y := x.coord i ∘ₗ o g
  let S := ⋃ i, Set.range (row i)
  have mem i g : row i g ∈ S := Set.mem_iUnion.mpr ⟨i,g,rfl⟩
  have span : Submodule.span k S = ⊤ := by
    have h : (Submodule.span k S).dualCoannihilator = ⊥ := by
      refine bot_unique fun y hy => s y (fun g => x.repr.injective ?_)
      rw [map_zero]; ext i
      exact (Submodule.mem_dualCoannihilator _).mp hy _ (Submodule.subset_span (mem i g))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span k S),h,Submodule.dualAnnihilator_bot]
  let := moduleTopology k (Dual k Y)
  have : IsModuleTopology k (Dual k Y) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd k (Dual k Y)
  have := IsModuleTopology.toContinuousSMul k (Dual k Y)

  have hc : IsCompact S := by
    refine isCompact_iUnion fun i => isCompact_range ?_
    refine (continuous_finsetSum _ fun j _ => ?_).congr fun g =>
      b.dualBasis.sum_repr (row i g)
    simp_rw [Basis.dualBasis_repr]
    exact (c (b j) (x.coord i)).smul (continuous_const (y := b.dualBasis j))
  obtain ⟨d,m,r⟩ := compact_maximal_basis b.dualBasis hc span
  let y := d.dualBasis.map (evalEquiv k Y).symm
  have e g i j : toMatrix y x (o g) i j = d.repr (row i g) j := by
    rw [toMatrix_apply]
    change evalEquiv k Y (y j) (row i g) = _
    rw [Basis.map_apply,LinearEquiv.apply_symm_apply,Basis.dualBasis_apply]
  refine ⟨y,fun g i j => (e g i j).symm ▸ r _ (mem i g) j,fun j => ?_⟩
  obtain ⟨i,g,z⟩ := Set.mem_iUnion.mp (m j)
  refine ⟨g,i,fun j' => ?_⟩
  dsimp only; rw [e,z,Basis.repr_self,Finsupp.single_apply]


open scoped NNReal

lemma UnitBox.mul [IsUltrametricDist k] {I J L : Type} [Fintype J]
    {A : Matrix I J k} {B : Matrix J L k} (a : UnitBox A) (b : UnitBox B) :
    UnitBox (A * B) := by
  intro i l
  rw [Matrix.mul_apply]
  change ‖∑ j, A i j * B j l‖₊ ≤ 1
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j _ => ?_
  change ‖A i j * B j l‖ ≤ (1:ℝ)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (a i j)).trans (b j l)

omit [Fintype I] in
lemma Stage.Detect.box {o : G → Matrix I J k} {L : Type} {A : Matrix J L k}
    (h : Stage.Detect o) (b : ∀ g, UnitBox (o g * A)) : UnitBox A := by
  intro j l
  obtain ⟨g,i,e⟩ := h j
  simpa [Matrix.mul_apply,e] using b g i l

namespace Stage
variable [Group G] {n m : ℕ} (b : Stage k G n m)

structure Box : Prop where
  V (g) : UnitBox (b.V g)
  R (g) : UnitBox (b.R g)
  P : UnitBox b.P
  J : UnitBox b.J
  T : UnitBox b.T

lemma box [IsUltrametricDist k] (d : Detect b.O) (w : b.Valid)
    (hv : ∀ g, UnitBox (b.V g)) (ho : ∀ g, UnitBox (b.O g)) : b.Box := by
  refine ⟨hv, fun g => d.box (fun f => ?_), by simpa using ho 1, d.box (fun g => ?_), d.box (fun g => ?_)⟩
  · simpa [O, Matrix.mul_assoc] using ho (f*g)
  · have h := (hv g⁻¹⁻¹).mul (ho g⁻¹)
    rwa [w.tilde,inv_inv] at h

  · rw [w.surj]
    intro i j; by_cases i=j <;> simp [Matrix.one_apply, *]

end Stage
end OAI.NumberTheory.Langlands.Reel
