module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Balcony
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Guests
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Print
import Mathlib.Tactic.Linarith

/-! # NoEncore from Curtain and Reseed -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open ArithmeticShtukas

open _root_.CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

theorem ending (curtain : Curtain) (re : Detect.Signal.Reseed) :
    NoEncore := by
  rintro R s P h c C sig pr ⟨rect,spin,hc,v,last⟩ arm pair
  have k : 0 < C := by linarith [pr.large]
  refine curtain hc (show 0 < 1/2/C/C by positivity) sig ⟨spin⟩ v arm pair ?_
  obtain ⟨_,_,_,_,_,_,choose⟩ := v.exists
  obtain ⟨σ,_⟩ := choose (fun _ => false)
  intro ε sm
  obtain ⟨δ,pos,print⟩ := printing sig pr re sm
  obtain ⟨E,O,F,tags,run,loc,h,res,cam⟩ := last δ pos
  obtain ⟨-,p⟩ := print E tags run h
  obtain ⟨q,hq,-,bound⟩ := run.cost
  refine p.sell ⟨pr.law 1 (by unfold dawn turn; omega),loc,run.exactL,?_,hq.le,bound,rect⟩ σ
    run.exactS res cam
  intro A
  have l := run.seed 0 le_rfl
  refine ⟨l.ge A.2.1 (by unfold Route.f; linarith [R.base_high]),?_⟩
  exact (R.Q 0).low_mono (l.low A.2.2) (by unfold Route.f; linarith [R.base_low])

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
