module

public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Physical presentation: local bounds

For adèlic rational bounds on a column space, we use the full `ℤ_[p]`-span of
the columns of `g : GL ι ℚ_[p]`. The digit label is the finite additive group
given by the relative quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Change of coordinates. -/
abbrev lin {K : Type*} [CommRing K] (g : GL ι K) : (ι → K) ≃ₗ[K] (ι → K) :=
  (GeneralLinearGroup.toLin g).toLinearEquiv

lemma lin_apply {K : Type*} [CommRing K] (g : GL ι K) (x : ι → K) :
    lin g x = g.val *ᵥ x := rfl

lemma lin_symm {K : Type*} [CommRing K] (g : GL ι K) :
    (lin g).symm = lin g⁻¹ := rfl

def lat (g : GL ι ℚ_[p]) : Submodule ℤ_[p] (ι → ℚ_[p]) where
  carrier := {x | ‖(lin g).symm x‖ ≤ 1}
  zero_mem' := by simp
  add_mem' := by
    rintro x y (hx : ‖_‖ ≤ _) (hy : ‖_‖ ≤ _)
    simpa only [Set.mem_ofPred_eq, map_add] using
      le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx hy)
  smul_mem' := by
    rintro c x (hx : ‖_‖ ≤ _)
    change ‖(lin g).symm ((c : ℚ_[p]) • x)‖ ≤ _
    rw [map_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one c)).trans hx

lemma mem_lat {g : GL ι ℚ_[p]} {x : ι → ℚ_[p]} :
    x ∈ lat g ↔ ‖(lin g).symm x‖ ≤ 1 := Iff.rfl

lemma coe_lat (g : GL ι ℚ_[p]) :
    lat g = ((lin g).symm ⁻¹' Metric.closedBall 0 1 : Set (ι → ℚ_[p])) := by
  ext x; simp only [SetLike.mem_coe, mem_lat, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]

lemma isOpen_lat (g : GL ι ℚ_[p]) : IsOpen (lat g : Set (ι → ℚ_[p])) := by
  rw [coe_lat]
  exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage
    (lin g).symm.toContinuousLinearEquiv.continuous

lemma isCompact_lat (g : GL ι ℚ_[p]) : IsCompact (lat g : Set (ι → ℚ_[p])) := by
  rw [coe_lat]
  exact (lin g).symm.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall _ _)

/-- Top modulo (intersection with) bottom. -/
abbrev Rel (g b : GL ι ℚ_[p]) := (lat g) ⧸ (lat b).comap (lat g).subtype

instance (g b : GL ι ℚ_[p]) : Finite (Rel g b) := by
  let : CompactSpace (lat g) := isCompact_iff_compactSpace.mp (isCompact_lat g)
  change Finite ((lat g) ⧸ ((lat b).comap _).toAddSubgroup)
  have : DiscreteTopology ((lat g) ⧸ ((lat b).comap (lat g).subtype).toAddSubgroup) :=
    QuotientAddGroup.discreteTopology ((isOpen_lat b).preimage continuous_subtype_val)
  exact finite_of_compact_of_discrete

def digit (g b : GL ι ℚ_[p]) : lat g →ₗ[ℤ_[p]] Rel g b := Submodule.mkQ _

end OAI.NumberTheory.Langlands.LatticeModifications.Period

