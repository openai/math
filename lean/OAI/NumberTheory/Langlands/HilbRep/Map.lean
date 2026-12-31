module

public import OAI.NumberTheory.Langlands.HilbRep.Vector
import OAI.LieTheory.Langlands.Ops
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Intertwining maps induce maps on smooth vectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
variable {π σ : HilbRep G} (L : π →L[ℂ] σ) (h : π.Intertwines σ L)

def Smooth.applyIntertwiner (x : π.Smooth) : σ.Smooth :=
  ⟨L x, by
    simp only [← h _ _]
    exact x.property.clm (L.restrictScalars ℝ)⟩

private lemma lift_dρ (X : LieAlg G) (x : π.Smooth) :
    Smooth.applyIntertwiner L h (π.dρ X x) = σ.dρ X (Smooth.applyIntertwiner L h x) := by
  apply Smooth.ext
  change L (π.dρ X x) = _
  have h₁ := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (π.hasDerivAt_dρ X x)
  have h₂ := σ.hasDerivAt_dρ X (Smooth.applyIntertwiner L h x)
  change HasDerivAt (fun t : ℝ => σ.ρ _ (L x)) _ _ at h₂
  simp only [← h _ _] at h₂
  exact h₁.unique h₂

private lemma lift_dρs (xs : List (LieAlg G)) (x : π.Smooth) :
    Smooth.applyIntertwiner L h (π.dρs xs x) = σ.dρs xs (Smooth.applyIntertwiner L h x) := by
  induction xs with
  | nil => rfl
  | cons X xs ih => rw [dρs_cons, dρs_cons, lift_dρ, ih]

/-- Apply a continuous linear intertwiner to smooth vectors. -/
def smoothMap : π.Smooth →L[ℂ] σ.Smooth where
  toFun := Smooth.applyIntertwiner L h
  map_add' x y := Smooth.ext (map_add L (x : π) y)
  map_smul' c x := Smooth.ext (map_smul L c (x : π))
  cont := (σ.smooth_continuous_iff).mpr fun xs => by
    simp only [← lift_dρs]
    exact L.continuous.comp ((π.sVal.comp (π.dρs xs)).continuous)

@[simp]
lemma val_smoothMap (x : π.Smooth) : (smoothMap L h x : σ) = L x :=
  rfl

lemma smoothMap_sρ (g : G) (x : π.Smooth) :
    smoothMap L h (π.sρ g x) = σ.sρ g (smoothMap L h x) :=
  Smooth.ext (h g x)

lemma smoothMap_dρ (X : LieAlg G) (x : π.Smooth) :
    smoothMap L h (π.dρ X x) = σ.dρ X (smoothMap L h x) :=
  lift_dρ L h X x

lemma smoothMap_dρs (xs : List (LieAlg G)) (x : π.Smooth) :
    smoothMap L h (π.dρs xs x) = σ.dρs xs (smoothMap L h x) :=
  lift_dρs L h xs x

end OAI.NumberTheory.Langlands.HilbRep
