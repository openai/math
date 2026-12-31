module

public import OAI.NumberTheory.Langlands.LatticeModifications.StepsBasic

import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Downward modifications

Taking a quotient and taking the preimage of a kernel give inverse bijections.
Here we do not yet address projectivity of the modified lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}

namespace Leg

lemma quotient (hz : IsRegular z) : Leg z (Ideal.Quotient.mk (Ideal.span {z})) :=
  ⟨hz, Ideal.Quotient.mk_surjective,
    fun _ ↦ Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton⟩

variable (H : Leg z π)
include H

lemma zero : π z = 0 := (H.kernel z).mpr dvd_rfl

lemma surj_change : Function.Surjective (toChange π V) := by
  have : RingHomSurjective π := ⟨H.surjective⟩
  apply LinearMap.range_eq_top.mp
  simpa only [spanMap_eq_map, Submodule.map_top] using (isBC_toChange π V).spanMap_top

open TensorProduct in
lemma change_eq_zero (x : V) : toChange π V x = 0 ↔ ∃ y, z • y = x := by
  refine ⟨fun hx ↦ ?_, by rintro ⟨y, rfl⟩; rw [map_smulₛₗ, H.zero, zero_smul]⟩
  let := π.toAlgebra
  have he : Function.Exact (LinearMap.mulLeft R z) (Algebra.linearMap R B) := by
    intro a
    exact (H.kernel a).trans (exists_congr fun _ ↦ eq_comm)
  have hm := rTensor_exact V he H.surjective ((1 : R) ⊗ₜ x)
  have hx' : (1 : B) ⊗ₜ[R] x = 0 := by
    have hb : IsBC (toChange (algebraMap R B) V) := isBC_toChange ..
    apply hb.fromTensor.injective
    rw [hb.fromTensor_tmul, one_smul, map_zero]
    exact hx
  obtain ⟨t, ht⟩ := hm.mp (by simp [hx'])
  obtain ⟨y, rfl⟩ := (TensorProduct.lid R V).symm.surjective t
  rw [lid_symm_apply, LinearMap.rTensor_tmul] at ht
  exact ⟨y, by simpa using congrArg (TensorProduct.lid R V) ht⟩

end Leg

/-- Image of the smaller module is already a submodule. -/
lemma mem_stepKernel (H : Leg z π) {x : Change π L} :
    x ∈ stepKernel π L M ↔ ∃ y : L, (y : V) ∈ M ∧ toChange π L y = x := by
  have : RingHomSurjective π := ⟨H.surjective⟩
  rw [stepKernel, spanMap_eq_map]
  exact Submodule.mem_map

lemma change_mem_stepKernel {x : L} (hx : (x : V) ∈ M) :
    toChange π L x ∈ stepKernel π L M :=
  mem_spanMap hx

lemma change_mem_stepKernel_iff (H : Leg z π)
    (hs : ∀ ⦃x : V⦄, x ∈ L → z • x ∈ M) (x : L) :
    toChange π L x ∈ stepKernel π L M ↔ (x : V) ∈ M := by
  refine ⟨fun h ↦ ?_, change_mem_stepKernel⟩
  obtain ⟨y, hy, hyx⟩ := (mem_stepKernel H).mp h
  obtain ⟨t, ht⟩ := (H.change_eq_zero (x - y)).mp (by rw [map_sub, hyx, sub_self])
  rw [← sub_add_cancel x y, ← ht]
  exact add_mem (hs t.2) hy

/-- Model for the quotient `L / M` as a `B`-module. -/
abbrev StepQuot (π : R →+* B) (L M : Submodule R V) :=
  Change π L ⧸ stepKernel π L M

/-- Canonical map to the quotient bundle. -/
def stepQuot (π : R →+* B) (L M : Submodule R V) : L →ₛₗ[π] StepQuot π L M :=
  (stepKernel π L M).mkQ.comp (toChange π L)

lemma surjective_stepQuot (H : Leg z π) :
    Function.Surjective (stepQuot π L M) :=
  (stepKernel π L M).mkQ_surjective.comp H.surj_change

lemma stepQuot_eq_zero (H : Leg z π)
    (hs : ∀ ⦃x : V⦄, x ∈ L → z • x ∈ M) (x : L) :
    stepQuot π L M x = 0 ↔ (x : V) ∈ M :=
  (Submodule.Quotient.mk_eq_zero _).trans (change_mem_stepKernel_iff H hs x)

variable (q : QuotientPoint B (Change π L) r)

lemma modify_le : modify q ≤ L := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2

lemma mem_modify (x : L) : (x : V) ∈ modify q ↔ toChange π L x ∈ q.kernel := by
  refine ⟨?_, fun h ↦ ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  cases show y = x from Subtype.ext he
  exact hy

lemma stepKernel_modify (H : Leg z π) :
    stepKernel π L (modify q) = q.kernel := by
  ext x
  rw [mem_stepKernel H]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_modify q _).mp hy
  · obtain ⟨y, rfl⟩ := H.surj_change x
    exact fun h ↦ ⟨y, (mem_modify q _).mpr h, rfl⟩

lemma isModification_modify (H : Leg z π) :
    IsModification z π r L (modify q) where
  le := modify_le q
  smul_mem := by
    intro x hx
    apply (mem_modify q (z • (⟨x, hx⟩ : L))).mpr
    rw [map_smulₛₗ, H.zero, zero_smul]
    exact zero_mem _
  hasRank := by
    rw [stepKernel_modify q H]
    exact q.hasRank

lemma point_modify (H : Leg z π) : (isModification_modify q H).point = q :=
  QuotientPoint.ext (stepKernel_modify q H)

lemma IsModification.modify_point (h : IsModification z π r L M) (H : Leg z π) :
    modify h.point = M := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (change_mem_stepKernel_iff H h.smul_mem x).mp hx
  · intro x hx
    exact ⟨⟨x, h.le hx⟩, change_mem_stepKernel hx, rfl⟩

/-- Classification of downward modifications (without lattice conditions). -/
def equivModify (H : Leg z π) (L : Submodule R V) (r : ℕ) :
    QuotientPoint B (Change π L) r ≃ { M // IsModification z π r L M } where
  toFun x := ⟨_, isModification_modify x H⟩
  invFun y := y.2.point
  left_inv x := point_modify x H
  right_inv y := Subtype.ext (y.2.modify_point H)

end OAI.NumberTheory.Langlands.LatticeModifications
