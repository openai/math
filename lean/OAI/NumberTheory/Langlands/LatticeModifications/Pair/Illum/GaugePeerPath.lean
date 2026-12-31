module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Equinox
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Addr

/-! # Peering induced by a zigzag -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT PIT.Upper
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
local notation "X" => f.bare U F m c

abbrev RouteMatrix (i j : (X).all.Eye) := MX ((f.years I).machine m) i.p.val.box j.p.val.box

abbrev imageAt (p : (X).Token) := (X).test.gen.obj p

/-- A zigzag of actual native matrix arrows at one width and rank 1, inducing
isomorphisms `δ` on raw readings and `e` between the two packet images in the tester. -/
inductive Routed (cheap : (I → Tokens) → Prop) (w : Qty) :
    (i j : (X).all.Eye) → IsoA i.raw j.raw → (imageAt i.p ≅ imageAt j.p) → Prop where
  | edge {i j δ e} (u : i.w = w) (v : j.w = w)
      (P : cheap (addr i.p)) (Q : cheap (addr j.p)) (M : RouteMatrix i j)
      (go : (X).edict.program.Go false i.p.val j.p.val M)
      (d : δ.hom = peerEdge i j ((X).edict.program.arrow i.p j.p M))
      (h : e.hom = (X).test.gen.map ((X).edict.program.arrow i.p j.p M)) :
      Routed cheap w i j δ e
  | symm {i j δ e} : Routed cheap w i j δ e → Routed cheap w j i δ.symm e.symm
  | trans {i j k δ δ' e e'} :
      Routed cheap w i j δ e → Routed cheap w j k δ' e' →
      Routed cheap w i k (δ.trans δ') (e ≪≫ e')

open Objective.Scope
variable [Db.Law] {a : (f.bare U F m c).Scope} {i j : a.Eye} {g : StarFinder f U F m c}

/-- A `Peers` with precisely the tester comparison induced by such a zigzag. -/
def StarFinder.Peers.Induced (p : g.Peers i j) (cheap : (I → Tokens) → Prop) :=
  ∃ e : imageAt i.p ≅ imageAt j.p,
    Routed cheap i.w (widen a.top i) (widen a.top j) p.δ e ∧ p.test = g.focus.adj e

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
