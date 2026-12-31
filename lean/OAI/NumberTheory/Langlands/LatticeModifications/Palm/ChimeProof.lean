module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Chime
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.SparkLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.PulseEdge

/-!
# Verifying Chime
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG PIT Supply Emission Wall Teller Lab

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {R : Roster} {S : Wall.Shape R} {Q : Counter S F}
  {D : Deposit (m.station U F) (x.wide p m) Q}
  {b : x.Buttons} {n : ℕ → ℕ}

open Chord
open scoped NNRat

variable [DepositLaw] [SparkLaw] [ReliefAPI] [Test.PushLaw] [Deposit.BillingLaw]
  [CanvasLaw]

-- Composite VP type equalities
set_option backward.isDefEq.lazyProjDelta false in
theorem chimes (h : D.Fits b n) (a : D.berth.feasible) : Chimes D a := by
  have on_ := h.served.on_
  have bond := on_.bond
  refine ⟨?_, ?_, ?_⟩
  · intro d z y w e dif
    obtain ⟨_,_,g,j⟩ := SparkLaw.spark bond on_.polished.toStocked
      (Heart.master _).toGood a d
    apply pulses_tilt g j z e
    rw [turnbill_off, time_one, one_smul]
    change y + -d.val = w
    rw [← dif, neg_sub, add_sub_cancel]
  · intro r X
    obtain ⟨η,v⟩ := bond.twists r
    exact (Test.PushLaw.undo _ η v D.berth.mint.metal.C X).1.map Iso.symm
  · intro r pos high X
    have em : ∃ c, D.teller.emits (r • Q.costs.scalar).val c true := by
      by_cases z : Q.costs.scalar.val = 0
      · simpa [z] using h.toPosted.kill true
      exact ⟨_, r, pos, (z · |>.elim), rfl, rfl, fun _ => high⟩
    obtain ⟨c,g,q⟩ := h.window.honest.radiant (d := r • Q.costs.scalar) em
    obtain ⟨η,v,u⟩ := ReliefAPI.sunny c bond.basic (bond.accord.eff _) g q
    exact (Test.PushLaw.undo _ η v D.berth.mint.metal.C X).2 (u rfl)

omit [Serre.Available] in
theorem chimeLaw : ChimeLaw := ⟨chimes⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Palm
