module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Mount

/-! # Echo for the day wheel -/

public noncomputable section
-- Composite definitional equalities.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Supply Wall Emission Peak Cleaver _root_.CategoryTheory DG

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {R : Roster} {S : Wall.Shape R}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
  {b : x.Buttons} {j : ℕ → ℕ} {u : x.Daywheel b j m F}
  {H : F → ℚ}

variable {f : D.berth.feasible}
  {θ : (x.venue U .direct F m).C ⟶ (D.drawer f).C}

namespace Quartz

variable [DepositLaw] [DayLaw] [CanvasLaw] [CastLaw] [PackLaw] [Test.RFLaw]

theorem echo (q : D.Quartz u) (h : D.Fits b j) (d : D.Pass)
    (k : D.Check f θ) (prize) :
    (q.glass H).Echo ⟨P.dir.old,prize⟩ D.metal f .direct θ
      (Slide.fuel D.metal) (Slide.surge D.metal) := by
  obtain ⟨w⟩ := k.slip
  obtain ⟨a⟩ := h.sight d
  obtain ⟨v⟩ := h.paidEye
  obtain ⟨i,⟨s⟩⟩ := q.mount h k w a v
  exact ⟨(alloy d).lift, q.iris f, alloy_good d,
    Metal.pack_good (fun _ => D.metal_good.metal),
    D.metal_good.metal.shows_pack, i, s.new, s.old⟩

end Quartz
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
