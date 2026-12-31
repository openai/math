module

public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TransverseWire

/-! Transfer transverse estimates to an arbitrary measured tensor realization. -/

public section

namespace OAI.NumberTheory.Langlands.Transverse.Projects
open scoped Ac

variable {A K : Ac.{0}} [Tensor A] [Tensor K] [Abel K] [Measured K] [TensorMeasured K]
variable {r : A → ℝ} (j : TFun A K) (hm : ∀ X, len K (j X) = r X)
variable {X W Y Z : A} {y ε : ℝ}
include hm

private theorem mass : j.wireSys.mass = r :=
  funext fun X => ((len K).sb_top _).trans (hm X)

theorem measuredKer {f : Mor (X ⊗ₒ W) Z}
    (hf : Projects r f y ε) (p : Sb (j X)) (hp : (len K).sb p ≤ y) :
    (len K).sb ((j.mul X W).hom.push ((tRight (j W)).sub p) ⊓ (j.map f).ker)
      ≤ ε * r W := by
  obtain rfl := mass j hm
  have b : Balanced j.wireSys.mass j.wireSys.ten j.wireSys.len p y 0 := by
    intro B U
    rw [zero_mul, add_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (j.wireSys.eval_mass.nonneg U))
    exact (j.wireSys.rk_rect U p).le
  have h := hf j.wireSys.eval_mass b
  rw [j.wireSys.scale_len, one_mul, zero_add] at h
  rw [← Mor.pull_bot]
  exact h

theorem le_measuredImage {f : Mor (X ⊗ₒ W) Z}
    (hf : Projects r f y ε) (p : Sb (j X)) :
    (min ((len K).sb p) y - ε) * r W ≤
      (len K).sb ((j.map f).push ((j.mul X W).hom.push ((tRight (j W)).sub p))) :=
  hf.image_flat (mass j hm) (p := p) (fun _ _ => j.wireSys.rk_rect ..)

theorem measuredImage {f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)}
    (hf : Projects r f (r Y) 0) (p : Sb (j X)) :
    (len K).sb ((j.map f).push ((j.mul X W).hom.push ((tRight (j W)).sub p))) =
      min ((len K).sb p) (r Y) * r W := by
  refine le_antisymm ?_ (by simpa only [sub_zero] using hf.le_measuredImage j hm p)
  obtain rfl := mass j hm
  rcases min_choice ((len K).sb p) (j.wireSys.mass Y) with h | h <;> rw [h]
  · have h := j.wireSys.eval_mass.map_le f (j.wireSys.ten.cyl W p)
    rw [j.wireSys.eval_mass.cyl] at h
    exact h
  · rw [← j.wireSys.mass_tensor]
    exact j.wireSys.rk_le_mass (j.wireSys.map f (j.wireSys.ten.cyl W p))

end OAI.NumberTheory.Langlands.Transverse.Projects
