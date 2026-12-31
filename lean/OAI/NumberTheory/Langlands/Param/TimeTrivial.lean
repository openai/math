module

public import OAI.NumberTheory.Langlands.ParamDefs
public import OAI.NumberTheory.Langlands.TimeGroup

/-!
# Time-trivial parameters

Parameters on `TimeGroup G` inflated from `G`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- The character is independent of time. Equivalently, `P` comes from a parameter on `G`. -/
def TimeTrivial (P : Param (TimeGroup G)) : Prop :=
  ∀ t g, P.char (t, g) = P.char (1, g)

theorem timeTrivial_comp_snd (Q : Param G) :
    (Q.comp (ContinuousMonoidHom.snd (Multiplicative ℝ) G)).TimeTrivial :=
  fun _ _ => rfl

variable {P : Param (TimeGroup G)}

/-- A time-trivial parameter is recovered by restricting to time zero. -/
theorem TimeTrivial.comp_snd (h : P.TimeTrivial) :
    (P.comp (ContinuousMonoidHom.inr ..)).comp (ContinuousMonoidHom.snd ..) = P :=
  ext (funext fun _ => (h ..).symm)

theorem TimeTrivial.comp (h : P.TimeTrivial) (f : H →ₜ* G) :
    (P.comp (TimeGroup.map f)).TimeTrivial :=
  fun t k => h t (f k)

end OAI.NumberTheory.Langlands.Param
