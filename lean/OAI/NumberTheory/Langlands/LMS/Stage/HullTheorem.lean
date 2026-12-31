module

public import OAI.NumberTheory.Langlands.LMS.Stage.Tests
public import OAI.NumberTheory.Langlands.LMS.DyadicMix
public import OAI.NumberTheory.Langlands.Swap

/-!
# Gaussian hull theorem (intermediate interface)

The saturation result before extracting the parallel world.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN

variable {V : Type} {n : V → ℝ}
  {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : Stage C n} {T : Stage D n}

def Hull.Mixes {k : Candidate S} (H : Hull k) : Prop :=
  ∀ A l, DyadicMix 1 (fun x : {x : k.Pt .gen A // H.Named .gen x} => x.val) l

def Jump.Mixes (j : Jump S T) : Prop :=
  ∀ A l, DyadicMix 1 (fun x : {x : S.G A // S.G.Centered x} => j.map .gen x.val) l

def GaussianHullTheorem : Prop :=
  ∀ {V : Type} {n : V → ℝ} {C : Ac.{0}} [Tensor C] [Rows C] (S : Stage C n),
    ∃ k : Candidate S, k.T.Stable ∧ (∀ A, (k.row A).dim = 1) ∧ ∃ H : Hull k, H.Mixes

end OAI.NumberTheory.Langlands.LMS.Stage
