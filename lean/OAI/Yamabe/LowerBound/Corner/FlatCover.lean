module

public import OAI.Yamabe.Surgery.Drilling.CapChart
public import OAI.Yamabe.Manifolds.Gram.Forms
import OAI.Yamabe.Manifolds.TorusSpectrum
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Gram.Basic

/-!
The flat cover of the corner tube and the action of its deck transformations.
-/

namespace OAI

@[expose] public noncomputable section
namespace Yamabe.LowerBound.Corner

open Surgery Manifolds

abbrev Cover := ℂ × ℝ × ℝ

def circleRotation (t : ℝ) : ℂ := AddCircle.toCircle (t : UnitAddCircle)

def reciprocalSlope (j : ℕ) : ℝ := 1 / (8 * j + 3)

/-- Unrolled → adapted. -/
def cover (j : ℕ) (x : Cover) : AmbientCapPoint :=
  (circleRotation (-(reciprocalSlope j * x.2.1)) * x.1, x.2.1, x.2.2)

theorem circleRotation_zero : circleRotation 0 = 1 := by simp [circleRotation]

theorem circleRotation_add (a b : ℝ) : circleRotation
    (a + b) = circleRotation a * circleRotation b := by
  simp [circleRotation, AddCircle.toCircle_add]

theorem norm_circleRotation (a : ℝ) : ‖circleRotation a‖ = 1 := by simp [circleRotation]

theorem smooth_circleRotation : Smooth ⊤ circleRotation := smooth_toCircle.comp smooth_coe_circle

theorem norm_cover (j : ℕ) (x : Cover) : ‖(cover j x).1‖ = ‖x.1‖ := by
  simp [cover, norm_circleRotation]

theorem surjective_cover (j : ℕ) : Function.Surjective (cover j) := by
  rintro ⟨z, a, b⟩
  refine ⟨(circleRotation (reciprocalSlope j * circleLog a) * z, circleLog a, circleLog b), ?_⟩
  simp [cover, ← mul_assoc, ← circleRotation_add, circleRotation_zero]

theorem localDiffeomorphismAt_cover (j : ℕ) (x : Cover) : LocalDiffeomorphismAt ⊤ (cover j) x := by
  let f (w : Cover) : Cover := (circleRotation (-(reciprocalSlope j * w.2.1)) * w.1, w.2)
  have hf : LocalDiffeomorphismAt ⊤ f x := by
    refine ⟨fun w => (circleRotation (reciprocalSlope j * w.2.1) * w.1, w.2), ?_, ?_, ?_, ?_⟩
    · exact ((smooth_circleRotation.comp_smoothAt (smoothAt_const.mul smoothAt_snd.fst).neg).mul smoothAt_fst).prodMk smoothAt_snd
    · exact ((smooth_circleRotation.comp_smoothAt (smoothAt_const.mul smoothAt_snd.fst)).mul smoothAt_fst).prodMk smoothAt_snd
    · simp [f, ← mul_assoc, ← circleRotation_add, circleRotation_zero]
    · simp [f, ← mul_assoc, ← circleRotation_add, circleRotation_zero]
  exact (LocalDiffeomorphismAt.id.prodMap ((localDiffeomorphismAt_coe_circle _).prodMap (localDiffeomorphismAt_coe_circle _))).comp (f := f) hf

/-- Euclidean background metric. -/
def euclidean : Gram Cover :=
  (Gram.std ℂ).cross ((Gram.std ℝ).cross (Gram.std ℝ))

theorem isGram_euclidean : IsGram euclidean :=
  (IsGram.std ℂ).cross ((IsGram.std ℝ).cross (IsGram.std ℝ))

def rotation (t : ℝ) : Cover →L[ℝ] Cover :=
  (ContinuousLinearMap.mul ℝ ℂ (circleRotation t)).prodMap (.id ℝ _)

theorem rotation_apply (t : ℝ) (x : Cover) : rotation t x = (circleRotation t * x.1, x.2) := rfl

theorem euclidean_rotation (t : ℝ) (u v : Cover) :
    euclidean (rotation t u) (rotation t v) = euclidean u v := by
  let L : ℂ →ₗᵢ[ℝ] ℂ :=
    ⟨(ContinuousLinearMap.mul ℝ ℂ (circleRotation t)).toLinearMap, by simp [norm_circleRotation]⟩
  simp only [euclidean, Gram.cross_apply, Gram.std_apply, rotation_apply]
  exact congrArg₂ (· + ·) (L.inner_map_map u.1 v.1) rfl

/-- Moving within a fiber extends as an affine Euclidean isometry. -/
theorem exists_deckRotation {j : ℕ} {x y : Cover} (h : cover j x = cover j y) :
    ∃ t : ℝ, ∀ w, cover j w = cover j (y + rotation t (w - x)) := by
  simp only [cover, Prod.mk.injEq] at h
  let t := reciprocalSlope j * y.2.1 + -(reciprocalSlope j * x.2.1)
  have hy : y.1 = circleRotation t * x.1 := by
    rw [circleRotation_add, mul_assoc, h.1, ← mul_assoc, ← circleRotation_add, add_neg_cancel, circleRotation_zero, one_mul]
  refine ⟨t, fun w => ?_⟩
  simp [cover, rotation_apply, h.2.1, h.2.2]
  rw [hy, ← mul_add, add_sub_cancel, ← mul_assoc, ← circleRotation_add]
  congr 2
  unfold t; ring

end Yamabe.LowerBound.Corner

end

end OAI
