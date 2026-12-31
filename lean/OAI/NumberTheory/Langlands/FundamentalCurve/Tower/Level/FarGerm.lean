module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelGeometryAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
import OAI.NumberTheory.Langlands.FundamentalCurve.FarBlock.Block

/-!
# The germ in the horizon criterion

`fc:binary:horizon`. We allow general return germs (as in Paper 1).
We choose shifts arbitrarily as a function of a prime evaluation,
allowed also to depend on the index time. For the blocks in Paper 2,
this means a choice for each (n, p, ω), by taking the index time n.

`via_beta`: one can find such a germ above any good prime ultrafilter.
Here and also for the special case of blocks itself (see Gate.Block's
results e.g. `GoodTriple.returnGerm`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Ground ArithmeticIntersections Filter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level) [L.CompactLaws]

/-- Choice of far shifts for evaluations. -/
structure FarChoices where
  far : PIndex B.P → L.ground.Far
  prime (i) : (far i).prime = i.2.1
  pt (i) : (far i).pt = L.compactPt (some i.2.1) i.2.2

instance : Nonempty L.FarChoices := by
  have e (i : PIndex B.P) : ∃ f : L.ground.Far, f.prime = i.2.1 ∧
      f.pt = L.compactPt (some i.2.1) i.2.2 := by
    let x := L.compactPt (some i.2.1) i.2.2
    have h : x.label = some i.2.1 := L.label_compactPt _ _
    obtain ⟨z, hz, t⟩ := (x.times (Real.log i.2.1.val)).mp (by
      rw [h, Place.ratEquiv_symm_some, Place.finite_times, FinPlace.q_rat]
      change _ ∈ AddSubgroup.zmultiples (Real.log ((FinPlace.ratEquiv
        (FinPlace.ratEquiv.symm i.2.1)).val : ℝ))
      rw [Equiv.apply_symm_apply]
      exact AddSubgroup.mem_zmultiples _)
    exact ⟨⟨_, x, z, h, t, hz⟩, rfl, rfl⟩
  choose f hp hx using e
  exact ⟨⟨f, hp, hx⟩⟩

namespace FarChoices

variable {L} (d : L.FarChoices)

/-- The resulting ultrafilter of far positions. -/
abbrev ultra (g : ReturnGerm B.P) : Ultrafilter L.ground.Far := g.ultra.map d.far

theorem via_beta {β} (h : GoodBeta β) :
    ∃ g : ReturnGerm B.P, (d.ultra g).map Far.prime = β := by
  obtain ⟨_, a, rfl⟩ := (FarBlock.goodBeta_iff B.P β).mp h
  obtain ⟨g, e⟩ := a.returnGerm
  refine ⟨g, ?_⟩
  rw [ultra, e, Ultrafilter.map_map, Ultrafilter.map_map]
  simp only [Function.comp_def, d.prime]

theorem escapes (g : ReturnGerm B.P) :
    Tendsto Far.prime (d.ultra g).toFilter cofinite := by
  apply tendsto_map'_iff.mpr
  simp only [Function.comp_def, d.prime]
  exact g.tendsto_prime

end FarChoices
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
