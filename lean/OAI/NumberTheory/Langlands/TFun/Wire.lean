module

public import OAI.NumberTheory.Langlands.Porthole.Display.DisplayPull
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.TFun.Coeff
import OAI.NumberTheory.Langlands.Low.Generic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.BiAF.BiPre

/-!
# External wires and audibility
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.TFun

open CategoryTheory.Langlands

open scoped Ac

open Law Low

variable {N D : Ac.{0}} [Tensor N] [Abel D] [Tensor D] [Measured D] [TensorMeasured D]

private def ray : (bright D).Display (tensorBi D) where
  exact := tRight_exact
  into _ _ := IsoA.refl _
  nat f g := by
    exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  image _ _ _ := Mor.aid_push _

variable [Abel N] [Measured N] [TensorMeasured N]
variable [RankGenerationAPI] [ModelAPI]

theorem external_of_audible (k : TFun N D) (d : k.toAF.SubquotDense)
    (h : k.wireSys.Audible) : k.External := by
  have scale : ((tensorBi D).pre (AF.id D) k.toAF).RightScaling := by
    intro X
    rw [BiAF.pre_right]
    exact ⟨_, tRight_scales (k X)⟩
  refine ((ray.pull k).audible_iff rfl d scale).mp (h.reflect ?_)
  exact {
    toHom := .id _
    rk_app := fun _ => (div_one _).symm
    app_cyl := fun _ _ _ => rfl
  }

end OAI.NumberTheory.Langlands.TFun
