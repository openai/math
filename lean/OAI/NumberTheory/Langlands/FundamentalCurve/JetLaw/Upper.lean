module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Charge
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Cell.CellCost
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Cell.Geometry
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Analysis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Cases

/-!
# Upper bound on integrated local colength
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections Arith TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {A : R.Bundle}

variable [Ambient R] [IsDense R]
variable [EvalRank] [SpCylAPI] [GermExactAPI] [HighAPI]
variable {l : t.Label G} {m : PrimeMotion P G} (γ : ReturnGerm P)
variable (ph : l.PrePhase m) (jet : Jet.SpecializationLaws l m.sample)
variable {p : Jet.Port L} {w} {f : Profile G} (fit : p.Fits w f)
variable {ι : Type} [Finite ι] {x : ι → Input A G}
variable (ok : ∀ j, (x j).OK m.sample)

include ph jet fit ok

theorem estimate (vt : (t.amplify A).Valid) (r : LatExpr ι) :
    LocalEstimate m.sample γ t.mult p f r x
      (charge ph.tape ph.label jet.toGenericLaws fit r ok) := by
  intro z ε hε
  obtain ⟨U,hU,c,hc,sh⟩ := sharp_all jet.toGenericLaws ok hε
  obtain ⟨S,hS,near⟩ := Cell.near m γ z hU
  refine ⟨c,hc,S,hS,?_⟩
  intro e eh box V sub inside room mild
  let C := Cell.ofInside m γ z inside eh
    (near.mono fun _ h y hy => h y (sub hy))
  let g := f.restrict V.measurableSet_coe
  have cf : C.Fits p g x := by
    refine ⟨Profile.Cell.layer_le.mpr ?_,box,?_⟩
    · intro y hy
      simpa only [g,Profile.coe_restrict,Set.indicator_of_mem hy] using room y hy
    · exact fun j y h => mild j y (V.support_layer e.B.age h.ne')
  exact C.bound ph jet vt (fit.mono (restrict_le _ _)) ok cf hε sh r

theorem total_le [SecondCountableTopology G] [T2Space G] (ha : A.Neutral)
    (hc : Control γ A) (reg : ∀ j, Probe.Regular ((x j).localProbe m.sample γ))
    (r : LatExpr ι) :
    t.mult * total γ f r (fun j => (x j).localProbe m.sample γ) ≤ fee l m.sample p w f r x := by
  have mt := ph.tape.mult_pos.le
  rcases le_or_gt A.rank 0 with h|h
  · apply le_trans (mul_nonpos_of_nonneg_of_nonpos mt _) (gap_nonneg ..)
    exact MeasureTheory.integral_nonpos fun z => (hc.density_le ..).trans
      (mul_nonpos_of_nonneg_of_nonpos (f.nonneg_apply z) h)
  have vt := TapeMap.valid_amplify t ha h ph.tape
  have k := (estimate γ ph jet fit ok vt r).total_le hc mt ph.tape.pos fit reg
  change _ ≤ fee _ _ _ _ (f.restrict MeasurableSet.univ) r x at k
  rwa [show f.restrict MeasurableSet.univ = f by ext; simp] at k

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
