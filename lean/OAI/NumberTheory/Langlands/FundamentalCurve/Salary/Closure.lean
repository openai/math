module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Payday.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Talent

/-!
# Payday from the contracts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open Entangle Reactor Hull Spindle Var ED ED.Code Down _root_.MeasureTheory
open scoped Ac

open Mirror Hull.Cross ED.Torsion

theorem payday [Division] [TorsionData] [Phases] [ReactorAPI] [HullAPI] [GeoAPI] :
    Payday where
  paid {M w C _ _ _ _ _ D _ _ _ _ _ _ N _ _ _ Λ _ _ _ I x Z V τ d s
      G _ _ _ S _ A F _ f y Ω _ r row} ci hd hs a stuck hr record := by
    classical
    refine windfall_paid hd a hr record
      (b := fun j ↦ (s.post w j).scanner)
      ?_ _ (hs.matching w) ci ?_
    · intro j
      refine ⟨(stuck j).linear, (stuck j).tints, fun z e ↦ ?_⟩
      have p := (stuck j).openSeal _ z e
      rw [hs.rate] at p
      obtain ⟨q,h,k⟩ := p
      exact ⟨q,h,fun u hu ↦ k hu⟩
    · intro i u full
      have v := hs.budgeted w i
      refine ⟨_, _, inferInstance, _, _, _, (fun j ↦ (Bundle.basic ((s.pre w i).frame j)).scanner),
        v.foil, ?_, fun j ↦ GeoAPI.pre (v.marker j) rfl full, rfl⟩
      intro c u m h
      exact v.budget c u m h

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
