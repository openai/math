module

public import OAI.NumberTheory.Langlands.HilbRep.Vector
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.Continuity

/-!
# Joint continuity of the group and Lie algebra actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open LieTheory.Langlands

open LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] (π : HilbRep G)

lemma val_dρ (X : LieAlg G) (v : π.Smooth) :
    (π.dρ X v : π) = leftD (fun g => π.ρ g v) 1 X := rfl

def dρLinear : LieAlg G →ₗ[ℝ] π.Smooth →L[ℂ] π.Smooth where
  toFun := π.dρ
  map_add' X Y := ContinuousLinearMap.ext fun v =>
    Smooth.ext (map_add (leftD (fun g => π.ρ g v) 1) X Y)
  map_smul' c X := ContinuousLinearMap.ext fun v =>
    Smooth.ext (map_smul (leftD (fun g => π.ρ g v) 1) c X)

@[simp] lemma dρLinear_apply (X : LieAlg G) : π.dρLinear X = π.dρ X := rfl

lemma dρ_add (X Y : LieAlg G) : π.dρ (X + Y) = π.dρ X + π.dρ Y := map_add π.dρLinear _ _

@[simp] lemma dρ_zero : π.dρ 0 = 0 := map_zero π.dρLinear

lemma dρ_smul (c : ℝ) (X : LieAlg G) : π.dρ (c • X) = c • π.dρ X := map_smul π.dρLinear _ _

lemma dρ_neg (X : LieAlg G) : π.dρ (-X) = -π.dρ X := map_neg π.dρLinear _

lemma dρ_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (LieAlg G))
    (X : LieAlg G) (v : π.Smooth) :
    π.dρ X v = ∑ i, b.coord i X • π.dρ (b i) v := by
  conv_lhs => rw [← dρLinear_apply, ← b.sum_repr X, map_sum]
  simp only [map_smul, sum_apply, smul_apply, dρLinear_apply]
  rfl

variable {α : Type*} [TopologicalSpace α]

lemma continuous_dρ_apply {f : α → LieAlg G} {v : α → π.Smooth}
    (hf : Continuous f) (hv : Continuous v) :
    Continuous (fun t => π.dρ (f t) (v t)) := by
  let b := Module.finBasis ℝ (LieAlg G)
  conv => arg 1; ext t; rw [dρ_basis π b]
  exact continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.comp hf).smul ((π.dρ _).continuous.comp hv)

lemma continuous_sρ_apply {g : α → G} {v : α → π.Smooth}
    (hg : Continuous g) (hv : Continuous v) :
    Continuous (fun t => π.sρ (g t) (v t)) := by
  apply π.smooth_continuous_iff.mpr
  intro xs
  simp_rw [dρs_sρ, val_sρ]
  apply π.continuous_ρ_apply hg
  apply π.sVal.continuous.comp
    (f := fun t => π.dρs (xs.map (Ad (g t)⁻¹)) (v t))
  induction xs with
  | nil => exact hv
  | cons X xs ih =>
    simp_rw [List.map_cons, dρs_cons]
    exact π.continuous_dρ_apply (continuous_Ad.comp (hg.inv.prodMk continuous_const)) ih

lemma continuous_sρ (v : π.Smooth) : Continuous (fun g => π.sρ g v) :=
  π.continuous_sρ_apply continuous_id continuous_const

lemma continuous_dρ (v : π.Smooth) : Continuous (fun X => π.dρ X v) :=
  π.continuous_dρ_apply continuous_id continuous_const

end OAI.NumberTheory.Langlands.HilbRep
