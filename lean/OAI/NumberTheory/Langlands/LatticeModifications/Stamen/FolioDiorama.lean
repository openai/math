module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Diorama
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel.Salary
import OAI.NumberTheory.Langlands.Price.Factor.FactorBasic

/-! The display of a metal actor preserves gauge purity -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Folio DG Bench _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I D ι : Type} [AddCommGroup D]
    {M : Machine I} {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}

variable {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A}
    {e : Performance (F.venue L m).C A} {p : Performance q.Y.metal.C A}

lemma diorama
    (lights : q.Lights e)
    (amp : q.c.Amplifies q.Y p)
    (dis : q.Displays e p) :
    Diorama q.gauge e q.c.action q.c.rank := by
  obtain ⟨_,play,_⟩ := lights.plays
  refine ⟨⟨q.ready.tails,play.liner.scale⟩,lights.revel,
    fun a => (play.good.scales a).exact, ?_⟩
  intro a v b h
  let i := (dis b).some.move v a
  have f := amp.factor a
  exact ⟨fun _ hp => q.Y.metal.price.high_iso (f.high (h.1 hp)) i.untri,
    q.Y.metal.price.low_iso (f.low h.2) i.untri⟩

omit [Serre.Available.{0}] in
lemma thread_weights (U : UFrame I) (B : I → Bench) :
    Lab.Venue.Revel.Weights (A := thread U B) Thread.wt :=
  ⟨(Bench.weight _ _).nonneg,(Bench.weight _ _).one,(Bench.weight _ _).add, Thread.width U B⟩

variable [Db.Law] [BUP.Law] [F.U.CI]
    {s : F.Setting} {l : F.Liner s}
    {w : s.Watts} (r : (l.glass L m).Ready)

theorem wind_diorama [WindLaw] [ScreenLaw] (bare : l.Bare) {b} (v : F.bill.Production L b)
    (o : F.Open) (c : w.Coherent) :
    ∃ e : Performance (F.venue L m).C F.thread, (l.wind w r).Lights e ∧
      Diorama (l.glass L m) e w.stage Thread.wt := by
  obtain ⟨_,amp,_,lights,dis⟩ := bare.winds r v o c
  exact ⟨_,lights,diorama lights amp dis⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
