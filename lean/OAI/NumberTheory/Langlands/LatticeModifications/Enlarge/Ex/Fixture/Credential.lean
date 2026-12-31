module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-! # Ex credential -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open _root_.CategoryTheory DG Lab

open PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

namespace Fixture

variable (e : Fixture K T)

/--
* Both venues can be presented on the smaller generators (Dense at Ready;
  `Ready.crop`).
* Any one covering probe suffices as a criterion, initial model property.
* Payment below includes preservation of generators by the ticket.
  The small generators suffice!
-/
structure Credential : Prop where
  valid : BP.Valid e.c e.rail e.gadget
  bareResolution : (e.u.A.gen e.c).Resolves e.bareIncl
  paidResolution : (e.paid.gen e.c).Resolves e.paidIncl
  bare : e.u.A.Dense e.c e.bareIncl
  paidSetup : e.bill.Setup
  paid_cast : e.bill.Cast
  paidReady : e.paid.Ready
  paidWorks : e.bill.studio.Works e.lab
  paidTiny : e.paid.Tiny e.c
  paid : e.paid.Dense e.c e.paidIncl
  offer {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ (Option e.u.F)}
      (b : e.bill.studio.test.Pencil d s) :
    s.Covers e.lab → e.bill.studio.High b →
    Offered e.c s ((e.bill.studio.film b).pre e.paidIncl) e.P e.Y
  domestic {B k q} :
    e.Credit B k q →
    Payment e.rail e.D e.P e.X (e.Y.pre e.yawZero) B k q
  accepts (m : Mail e.D) (x : e.G.Rep m.room.C.Obj)
      (Q : Venue e.lab) (y : e.H.Rep Q.C.Obj) {B k q} :
    Retains m e.X x → Q.Staffed → Receives e.P Q e.Y y →
    Payment e.rail m.room Q x (y.pre e.yawZero) B k q →
      e.Award B k (m.restrict q)

end Fixture
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
