module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fiscal
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Lumina
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fuel
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Market.Courier

/-! Preparation of station geometry. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stereo Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type} [GeneralizedBooleanAlgebra M]
    {σ : Tide.Strait t} {c : Trolley h M} {p : x.Buttons} {s : ℕ → ℕ} {fee : Qty → M → ℝ}

theorem Market.weather [CanvasLaw] [CastLaw] [LuminaLaw] [Test.OperatorLaw]
    [Shuttle.TicketLaw] (k : Market p s σ c) (free : Free σ c fee) (f : Fiscal σ c fee)
    {d e} (a : h.billX.Production t.fx.cone d) (b : h.billY.Production t.fy.cone e) :
    Weather c := by
  have g := k.valid.gx
  have u := g.choose_spec.gift
  have vx := a.valid
  have vy := b.valid
  have n : ∃ D : Gleaner x U m, D.Good 1 := ⟨_,(coeff x U m).master.toGood⟩
  obtain ⟨D,gd⟩ := n

  have left (C : Gleaner x U m) (gc : C.Good 1) := LuminaLaw.glows k.valid.gx gc
  have right (C : Gleaner x U m) (gc : C.Good 1) := LuminaLaw.glows k.valid.gy gc
  have rayX C gc := ray a.rich (left C gc)
  have rayY C gc := ray b.rich (right C gc)
  have light (C : Gleaner x U m) (gc : C.Good 1) : Lit c C := by
    obtain ⟨_,A,hl,_⟩ := rayX C gc
    obtain ⟨_,B,hr,_⟩ := rayY C gc
    exact ⟨gc,(left C gc).draw,(right C gc).draw,
      ⟨_,A, fun v => hl (k.tailX v)⟩, _,B, hr k.tailY⟩


  refine ⟨⟨_,_,k.valid⟩, ?_, ?_, k.spool free f a.toStocked.cast, k.tailX, ?_, ?_⟩
  · exact ⟨f.complete,k.sill u.hinged a.rich.resolves, u.hinged, light, ⟨D,light _ gd⟩,
      fun v q => ⟨_,_,(f.purse _ _ _ v.3 q.2).funds⟩⟩
  · exact ⟨fun hz => ⟨direct vx hz, u.whole hz⟩, linkage vx gd, linkage vy gd,
      fun _ g _ => fuel vx g h.tX.tail_true, fun _ g _ => fuel vy g k.tailY⟩
  · intro C gc
    obtain ⟨_,A,hl,s⟩ := rayX C gc
    exact ⟨_,A,s,fun v => hl (k.tailX v)⟩
  · intro C gc
    obtain ⟨_,B,hr,s⟩ := rayY C gc
    exact ⟨_,B,s,hr k.tailY⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
