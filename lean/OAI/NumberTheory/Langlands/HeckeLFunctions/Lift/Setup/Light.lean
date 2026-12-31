module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Equation

/-!
# Bracket 1 off profile support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


variable {U} {X : D.Test} {s : U.ord.S} {p : P}

lemma logU_one : U.logU s X 1 = 0 := by
  funext i
  rw [logU_apply, Pi.one_apply, map_one, Trop.prin_one]
  rfl

lemma Equation.one (h : (U.ord.patch s).on X = ⊤) (hp : U.ord.Fits s p) :
    U.Equation s X p 1 := by
  obtain ⟨_, -, he, he'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  refine ⟨hp,⟨0,le_rfl,.zero,_,he,he',fun i => ?_⟩, by rw [logU_one]; exact .zero⟩
  rw [smul_zero, Pi.one_apply]
  refine ⟨hp,.zero, ?_, ?_⟩
  · simpa using Orders.Bound.of_full hp h
  · simpa using Orders.Bound.of_full hp.neg h

theorem presented_off_support [Points k] [HaveOmega k]
    (h : (U.ord.patch (U.ord.support p)).on X = ⊤) :
    U.ext.Presented (Y := X) 0 p 0 := by
  have := (Equation.one h (p := p) (show U.ord.support p ≤ _ from le_rfl)).presented
  rwa [logU_one, Deco.dsym_zero, neg_zero] at this

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
