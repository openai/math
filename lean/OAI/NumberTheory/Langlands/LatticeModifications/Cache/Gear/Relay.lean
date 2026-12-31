module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Connect
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.BeamLaw

/-! # Independent wings sharing a scope -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

open Filter

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {n : T.Records} {π : U.Branch V}
variable (k : Shift x π y)
variable {A : x.Layouts} {B : y.Layouts} (C : x.Layouts) (D : y.Layouts) (G : Face)

lemma relay {σ : Type} [Fintype σ] {d s}
    (l : LensDial ((k.resize A B).projector F m n) (σ := σ) d s)
    (w : ((k.resize C D).projector G m n).scope.Whole) :
    ∀ᶠ u in narrow ((k.resize C D).projector G m n), Nonempty (Ribbon u l.left.batch l.right.batch l.src.reel l.tgt.reel) :=
  Faces.ribbon (P := ((k.resize C D).projector G m n)) l.faces w

variable {α : house (x.resize A) U F m ⟶ house (y.resize B) V F n}

lemma relay_tolls (u : ((k.resize C D).projector G m n).Band)
    (g : LensLeg ((k.resize A B).projector F m n) α)
    {i j : g.wing.core.Obj} (e : g.wing.core.edge i j) :
    (u.seed i.val).Tolls (u.seed j.val) e.shoot.mx
      (g.wing.peg e).shoot.mx (g.wing.tip e).shoot.mx := by
  have h : Sold ((k.resize C D).projector G m n) i.val j.val e.shoot (g.wing.peg e).shoot (g.wing.tip e).shoot :=
    Blade.sold g.emits.admits e
  exact h.tolls u

/-! Alternatively, take all ribbons on a joint band.

Use e.g. C,D = asWorn. Here we transmit the ribbon back at subslot
projector to perform on the subslot.
-/

open Emission.Projector
variable {k C D G}
variable {σ : Type} [Fintype σ] {d s}
variable (g : LensLeg ((k.resize A B).projector F m n) α)
variable (l : LensDial ((k.resize A B).projector F m n) (σ := σ) d s)
variable {u : ((k.resize C D).projector G m n).Band}
variable (z : Ribbon u l.left.batch l.right.batch l.src.reel l.tgt.reel)

abbrev transmit
    (z : Ribbon u l.left.batch l.right.batch l.src.reel l.tgt.reel) :
    l.Match ⟨u.atRow,u.good,u.large⟩ :=
  ⟨⟨z.stamp.pkt,z.stamp.left,z.stamp.right⟩,z.pair,z.left,z.right⟩

lemma transmit_place (c) (t)
    (p : ((k.resize C D).projector G m n).Plugged) :
    let v : ((k.resize A B).projector F m n).Band := ⟨u.atRow,u.good,u.large⟩
    let z' := transmit l z
    ((z'.stamp.mul (v.seed c)).mul (Ribbon.tick z' t)).place g.plug =
      ((z.stamp.mul (u.seed c)).mul (z.tick t)).place p := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
