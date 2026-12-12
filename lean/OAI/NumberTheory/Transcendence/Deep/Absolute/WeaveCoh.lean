module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Weave

/-! Operations at the coefficient level induce operations on cohomology. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Weave

open AlgebraicGeometry Arith.Local

universe u v

abbrev Series (J : Type*) [Category* J] := ℕ → Jᵒᵖ ⥤ Cx.{u}

variable {p : ℕ} [Fact p.Prime]
  {J : Type*} [Category* J] {bc : GQp p → J ⥤ J}

abbrev Series.Map (P : Series.{u} J) (Q : Series.{v} J) := ∀ L, Cx.NatX (P L) (Q L)

structure Actions (bc : GQp p → J ⥤ J) (P : Series J) where
  res {L K : ℕ} (h : (K : ℕ∞) ≤ L) (g : GQp p) :
    Cx.NatX (P L) ((bc g).op ⋙ P K)
  cup (L : ℕ) : Cx.PairingF (P L) (P L) (P L)


structure Preserves {P : Series.{u} J} {Q : Series.{v} J} (a : Actions bc P) (b : Actions bc Q)
    (t : P.Map Q) : Prop where
  res {L K : ℕ} (h : (K : ℕ∞) ≤ L) (g : GQp p) :
    ((t K).whisker (bc g).op).comp (a.res h g) = (b.res h g).comp (t L)
  cup (L : ℕ) : (a.cup L).Maps (b.cup L) (t L) (t L) (t L)

abbrev schBC (g : GQp p) : Sch p ⥤ Sch p :=
  SFT.baseChangeFunctor (Sp.map g.toRingHom)

abbrev snBC (g : GQp p) : SNC (Qpbar p) ⥤ SNC (Qpbar p) :=
  SnPair.baseChangeFunctor (Sp.map g.toRingHom)

abbrev Series.coh (P : Series.{1} (Sch p)) : Fam p :=
  fun L X i => (X.coh (P L)).H i

variable {P Q : Series.{1} (Sch p)}

abbrev cohMap (t : P.Map Q) : P.coh.Map Q.coh :=
  fun L X i => (X.cohNat (t L)).H i

abbrev Actions.ops (a : Actions schBC P) : Ops P.coh where
  res h g f := (f.pull (a.res h g)).H _
  shift {_ X} _ _ _ h := (X.HShift _ h).toAddMonoidHom
  cross h := ((a.cup _).cross.cell _ _).H h


lemma Preserves.morph {a : Actions schBC P} {b : Actions schBC Q} {t : P.Map Q}
    (ht : Preserves a b t) :
    Morph a.ops b.ops (cohMap t) where
  res h g f x :=
    Cx.square_H_apply (f.pull_square (a.res h g) (b.res h g) (t _) (t _)
      (fun X => congrArg (fun m => Cx.NatX.app m (Opposite.op X)) (ht.res h g))) x
  shift h x := (Cell.HShift_nat _ h (t _) x).symm
  cross h x y := (ht.cup _).cross.cell.H h x y

abbrev Actions.restrict {P : Series.{u} (Sch p)} (a : Actions schBC P) :
    Actions snBC (fun L => Deligne.restrictBasis (P L)) where
  res h g := Deligne.restrictOver (a.res h g)
  cup L := (a.cup L).whisker _

end OAI.NumberTheory.Transcendence.Deep.Weave
