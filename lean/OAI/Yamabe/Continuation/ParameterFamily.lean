module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI

/-! A finite-dimensional family of forcing coefficients, including path time. -/

@[expose] public section
noncomputable section
namespace Yamabe.Continuation

/-- Stabilization stage; `e` is the forward-time unit with no forcing. -/
structure ParameterStage (I : Type) where
  parameters : Type
  [add : NormedAddCommGroup parameters]
  [mod : NormedSpace ℝ parameters]
  [fd : FiniteDimensional ℝ parameters]
  time : parameters →L[ℝ] ℝ
  e : parameters
  time_e : time e = 1
  L : Type
  [fin : Fintype L]
  labels : L → I
  weight : L → parameters →L[ℝ] ℝ
  weight_e : ∀ i, weight i e = 0

namespace ParameterStage
attribute [instance] add mod fd fin

variable {I J : Type}

/-- Path alone. -/
@[implicit_reducible]
def base (I : Type) : ParameterStage I where
  parameters := ℝ
  time := .id ..
  e := 1
  time_e := rfl
  L := Empty
  labels := Empty.elim
  weight := Empty.elim
  weight_e i := i.elim

/-- Add probe parameters, product def-eq on the right. -/
@[implicit_reducible]
def extend (s : ParameterStage I) [Fintype J] (j : J → I) : ParameterStage I where
  parameters := s.parameters × (J → ℝ)
  time := s.time.comp (.fst ..)
  e := (s.e, 0)
  time_e := s.time_e
  L := s.L ⊕ J
  labels := Sum.elim s.labels j
  weight := Sum.elim (fun i => (s.weight i).comp (.fst ..))
    (fun i => (ContinuousLinearMap.proj i).comp (.snd ..))
  weight_e := by
    rintro (i | i)
    · exact s.weight_e i
    · rfl

end ParameterStage
end Yamabe.Continuation

end

end

end OAI
