module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.CProfiles
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.MotionMeasure

/-!
# Substitution formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open CompactlySupported TimeGroup

section

variable {X : Type} [TopologicalSpace X]

def reweight (e : X ≃ₜ X) (w : X → ℝ) (hw : Continuous w) :
    C_c(X, ℂ) →ₗ[ℂ] C_c(X, ℂ) where
  toFun f := {
    toFun := fun x => w x • f (e x)
    continuous_toFun := by fun_prop
    hasCompactSupport' := by
      change HasCompactSupport (w • (⇑f ∘ e))
      apply HasCompactSupport.smul_left
      exact (f.comp e.toCocompactMap).hasCompactSupport }
  map_add' f g := by ext1 x; exact smul_add (w x) (f (e x)) (g (e x))
  map_smul' c f := by ext1 x; exact smul_comm (w x) c (f (e x))

lemma reweight_apply (e : X ≃ₜ X) (w : X → ℝ) (hw) (f x) :
    reweight e w hw f x = w x • f (e x) := rfl

end

variable {K : Type} [Group K] [TopologicalSpace K]

section

variable [IsTopologicalGroup K]

def swing (r s : TimeGroup K) : C_c(TimeGroup K, ℂ) →ₗ[ℂ] C_c(TimeGroup K, ℂ) :=
  reweight ((Homeomorph.mulLeft r).trans (Homeomorph.mulRight s⁻¹))
    (fun _ => scale r) continuous_const

def checkGraph : C_c(TimeGroup K, ℂ) →ₗ[ℂ] C_c(TimeGroup K, ℂ) :=
  reweight (Homeomorph.inv _) (fun z => scale z⁻¹) (by fun_prop)

lemma swing_apply (r s : TimeGroup K) (b z) :
    swing r s b z = scale r • b (r * z * s⁻¹) := rfl

variable (b : C_c(TimeGroup K, ℂ))

lemma checkGraph_apply (z) :
    checkGraph b z = scale z⁻¹ • b z⁻¹ := rfl

lemma swing_one : swing 1 1 b = b := by
  ext1; simp [swing_apply]

lemma swing_mul (r s t u) :
    swing (r*t) (s*u) b = swing t u (swing r s b) := by
  ext1; simp [swing_apply, scale_mul, mul_assoc]
  ring

lemma checkGraph_checkGraph : checkGraph (checkGraph b) = b := by
  ext1 z; simp [checkGraph_apply, scale_ne_zero]

lemma swing_checkGraph (r s) :
    swing r s (checkGraph b) = checkGraph (swing s r b) := by
  ext1 z
  simp [swing_apply, checkGraph_apply, scale_mul, mul_assoc]
  field_simp [scale_ne_zero]

end

variable [GalCompact K] [Stabilizers K]

def turnC (r : TimeGroup K) : C_c(PlacePt K, ℂ) →ₗ[ℂ] C_c(PlacePt K, ℂ) :=
  reweight (Homeomorph.smul r) (fun _ => scale r) continuous_const

variable (u : C_c(PlacePt K, ℂ))

lemma turnC_apply (r x) : turnC r u x = scale r • u (r • x) := rfl

lemma turnC_one : turnC 1 u = u := by
  ext1; simp [turnC_apply]

lemma turnC_mul (r s) : turnC (r*s) u = turnC s (turnC r u) := by
  ext1; simp [turnC_apply, scale_mul, mul_smul]
  ring

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
