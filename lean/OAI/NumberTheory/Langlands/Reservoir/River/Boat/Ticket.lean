module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner.Bare.Boarding
public import OAI.NumberTheory.Langlands.Reservoir.Yard
public import OAI.NumberTheory.Langlands.Reservoir.Manifest

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT Filter DG _root_.CategoryTheory
namespace River.Boat

variable {I δ ι : Type} [AddCommGroup δ] {R : River I}
  {b : R.Boat} {F : Folio b.M δ ι}
  [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0, 0}]
  {w : Width} {l : F.Liner (R.eye F.U w)}

variable (n : l.Bare)
  {E : DGCat.{0}} [Stable E] {y : F.seeds.Rep E.Obj}
  [F.U.CI] [Db.Law] [BUP.Law]
  {Γ : E.Obj ⥤ (D F.U R.P w).Obj} {p : F.Token}

abbrev ticket [Rollout.Tools]
    (r : Receipt y F.roll (l.view.cat ⋙ Db.stepUp F.U (ap R.P w)) Γ p)
    (s : Sails w y) (k : F.hedge.Oar) (x : F.seeds.Obj) (hx : F.roll.live x p) :
    Manifest (s.feed k x) k.m (l.wire x p hx) Γ where
  pin := n.board r x hx
  square X Y f := n.board_load r x hx k.clear X Y (k.move f) (k.secure f)

end River.Boat
end OAI.NumberTheory.Langlands.Reservoir
