module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.InputData


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix

variable {Ω I J : Type} {u : Ultrafilter Ω}

def Views {R : Type*} [Field R] (A : Matrix I I R) (V : Submodule R (I → R)) : Prop :=
  ∃ s : Set I, V = Submodule.span R (A.col '' s)

variable [Fintype I]

/-- Cast a germ integral matrix to germ complex. -/
abbrev complexGermMatrix (M : Matrix J I (UltraGerm u ℤ)) : Matrix J I (UltraGerm u ℂ) :=
  M.map (glow u)

variable (K : LogScale u)

/-- Small integral, injective, with induced weights. -/
structure Into (w : I → ℤ) (v : J → ℤ) (M : Matrix J I (UltraGerm u ℤ)) : Prop where
  small : K.log.All .sub M
  wt : pull (complexGermMatrix M) (std (-v)) = std (-w)

/-- Small integral, surjective after scalar extension, with induced weights. -/
structure OutOf (w : I → ℤ) (v : J → ℤ) (M : Matrix J I (UltraGerm u ℤ)) : Prop where
  small : K.log.All .sub M
  wt : push (complexGermMatrix M) (std (-w)) = std (-v)

variable (ξ : Splits)

namespace Pack

/-- Flags induced on a subgroup. -/
def cutIn (Y : Pack u J) (w : I → ℤ) (M : Matrix J I (UltraGerm u ℤ)) : Pack u I :=
  ⟨w, fun r => pull (complexGermMatrix M) (Y.flag r)⟩

/-- Flags induced on a quotient. -/
def cutOut (X : Pack u I) (v : J → ℤ) (M : Matrix J I (UltraGerm u ℤ)) : Pack u J :=
  ⟨v, fun r => push (complexGermMatrix M) (X.flag r)⟩

variable [DecidableEq I]

/-- Suitable frame for a slot. -/
def ShowsSlot (X : Pack u I) (r : Fin 3) (A : Matrix I I (UltraGerm u ℂ)) : Prop :=
  Feasible K ξ r X.wt A ∧ ∃ d, Shows (X.flag r) d A

def Threads (X : Pack u I) (V : Submodule (UltraGerm u ℂ) (I → UltraGerm u ℂ)) : Prop :=
  ∀ r, ∃ A, X.ShowsSlot K ξ r A ∧ Views A V

end Pack

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
