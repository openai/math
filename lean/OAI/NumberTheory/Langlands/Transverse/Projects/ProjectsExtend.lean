module

public import OAI.NumberTheory.Langlands.Transverse.Balance
import OAI.NumberTheory.Langlands.TensorPP.PPPull
import OAI.NumberTheory.Langlands.PPLengthBasic

/-!
# Projection persists in extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

variable {D : Ac.{0}} [Tensor D] {s : D → ℝ}
  {X W Y : C} {f : Mor (X ⊗ₒ W) Y} {y ε : ℝ}

/-- A perfect projection works also at all thresholds with corresponding defect. -/
theorem Projects.threshold (hf : Projects r f y 0) (z : ℝ) :
    Projects r f z (max (z - y) 0) := by
  intro _ _ _ h _ _ hb
  simpa only [mul_zero, add_zero] using hf h (hb.shift h y)

/-- Universal projection persists along any size-preserving functor. -/
theorem Projects.extend (hf : Projects r f y ε)
    (F : TFun C D) (hs : ∀ Z, s (F Z) = r Z) :
    Projects s ((F.mul X W).hom ≫ₐ F.map f) y ε := by
  rw [projects_iff_image]
  intro Q T L h V η hb
  have e : Eval r (T.pull F) (L.pull F.toAF) := by
    constructor
    · intro B x y hxy
      exact h.mono hxy
    · intro B A x
      rw [T.pull_cyl]
      change Q.pred (F A) at x
      change L (Q.map (F.mul A B).hom (T.cyl (F B) x)) = L x * r B
      rw [h.map_hom, h.cyl, hs B]
  have b : Balanced r (T.pull F) (L.pull F.toAF) (X := X) V y η := by
    intro B U
    rw [T.pull_rect]
    change Q.pred (F B) at U
    change L (Q.map (F.mul B X).hom (T.rect U V)) ≤ L U * y + η * r B
    rw [h.map_hom, ← hs B]
    exact hb _ U
  have eq : scale (P := Q.pull F.toAF) (L.pull F.toAF) = scale L := by
    change L (⊤ : Q.pred (F (tUnit C))) = _
    rw [← Q.map_hom_top F.unit, h.map_hom]
    rfl
  rw [Q.map_seq, hs W, ← eq]
  exact hf.image e b

end OAI.NumberTheory.Langlands.Transverse
