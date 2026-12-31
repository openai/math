module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Access
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Plaza
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Rat
public import OAI.NumberTheory.Langlands.EquivDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.Sq.Sq
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.RatSub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Sq.SqBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Common generic and common rational category (det:axis (5),(6)). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Vertical
open scoped Ac

section tools
variable {N : Ac.{0}} [Tensor N] {R S : Arith} (F : TFun N R.B) {G : TFun N S.B}

abbrev fractions : Hall N where
  C := R.RatCat
  wire := F.seq R.ratClass.inclT

abbrev world : Hall N where
  C := R.G
  wire := F.seq R.genT

def forget : WireSquare (fractions F).wire (world F).wire where
  emb := R.ratClass.genT
  scales := rat_scales
  iso := {
    app _ := .refl _
    natural f := (Mor.seq_aid ((world F).wire.map f)).trans (Mor.aid_seq _).symm
    mul X Y := by
      change (aid _ ≫ₐ _) ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ _
      erw [Mor.seq_aid, Mor.aid_seq, tMap_aid, Mor.aid_seq]
      rfl
    unit := by
      change (aid _ ≫ₐ _) ≫ₐ aid _ = _
      erw [Mor.seq_aid, Mor.aid_seq]
      rfl
  }

variable {F}

def Sized (f : BasedTMap F G) : Prop := ∀ X, S.rank (f.g X) = R.rank X

def deposit (f : BasedTMap F G) (h : Sized f) :
    WireSquare (fractions F).wire (fractions G).wire where
  emb := f.ratT
  scales := AF.scales_one_iff.mpr ⟨f.exact_ratAF, fun X => h (R.ratClass.gen X)⟩
  iso := {
    app X := S.ratClass.incl.iso (f.iso.app X)
    natural g := rat_faithful (f.gTI.natural g)
    mul X Y := rat_faithful (f.gTI.mul X Y)
    unit := rat_faithful f.gTI.unit
  }

theorem cash {X} (p : Sb ((fractions F).wire X)) :
    (forget F).cut p = R.ratClass.gen.sub p := Mor.aid_push _

theorem deposit_cut (f : BasedTMap F G) (h : Sized f) {X} (p : Sb ((fractions F).wire X)) :
    (forget G).cut ((deposit f h).cut p) = f.cut ((forget F).cut p) := by
  erw [cash, cash, WireSquare.cut_apply, BasedAddMap.cut,
    rat_exact.sub_push]
  have H := (f.exact_ratAF.seq_sub S.ratClass.gen p).symm.trans (rat_exact.seq_sub f.g p)
  exact congrArg (f.giso X).hom.push H

end tools

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (D : Family T)
  {J : Type} [Finite J] (o : J) (L : T.Level)

/-- For the common generic category at level L we use one of the
vertical generic categories (`o`). `Listen` identifies a possibly
different vertical generic category with that one, over the wires. -/
structure Listen (i : J) extends
    WireSquare (world (V D i L).F).wire (world (V D o L).F).wire where
  read {X} (p : ((V D i L).bundle X).Cut) :
    (V D o L).see (toWireSquare.cut p) = (V D i L).see p
  onWires : toWireSquare.cut.Surjective
  equivalence : emb.IsEquiv

variable {D o L}

def Listen.way {i} (l : Listen D o L i) :
    WireSquare (fractions (V D i L).F).wire (world (V D o L).F).wire :=
  (forget _).seq l.toWireSquare

abbrev Venue (l : ∀ i, Listen D o L i) :=
  Plaza (G := world (V D o L).F) (H := fun i => fractions (V D i L).F)
    (fun i => (l i).way)

variable (D)

/-- Common categories and their properties. -/
structure CommonAt (o : J) (L : T.Level) : Prop where
  ambient (i : J) : Nonempty (Listen D o L i)
  venue (l : ∀ i, Listen D o L i) : Nonempty (Venue l)
  stable {l : ∀ i, Listen D o L i} (P : Venue l) (U : P.C) :
    ∃ W, len B.R.N W = 1 ∧ ∃ X, Nonempty (IsoA (U ⊗ₒ P.wire W) (P.wire X))
  /-- Compatible functor to common rational category from unary rational
  category along any leg. Use with the entrances from `Access`. -/
  leg {l : ∀ i, Listen D o L i} (P : Venue l) (j : J)
    (f : ∀ i, BasedTMap (H L).F (V D i L).F)
    (h : ∀ i, Sized (f i)) (place : ∀ i, Entrance j (f i)) :
    ∃ g : WireSquare (fractions (H L).F).wire P.wire,
      ∀ i, Nonempty (Compare (g.seq (P.toSide i)) (deposit (f i) (h i)))

def Common : Prop :=
  ∀ {J : Type} [Finite J] (o : J) (L), CommonAt D o L

variable {D} {o : J} {L : T.Level} {l : ∀ i, Listen D o L i} (P : Venue l)
  {X : B.R.N}

/-- A cut at this level rational in every axis. -/
def Eligible (L : T.Level) (p : (T.prod J).pred X) : Prop :=
  (T.stages (fun _ => L)).mem p ∧ ∀ i, T.d i p ≠ ⊥

def stamp : P.wire.wireSys.Emb (T.prod J) :=
  (V D o L).emb.comp P.bottom.cut

private theorem stamped (i : J)
    {r : Sb ((world (V D o L).F).wire X)} (p : Sb ((fractions (V D i L).F).wire X)) :
    (l i).way.cut p = r ↔
      (V D i L).see ((forget (V D i L).F).cut p) = (V D o L).see r := by
  rw [Listen.way, WireSquare.seq_cut, WireSys.Emb.comp_app, ← (l i).read]
  exact (V D o L).emb.injective.eq_iff.symm

theorem stamp_side (i : J) (p : Sb (P.wire X)) :
    (V D i L).see ((forget (V D i L).F).cut ((P.toSide i).cut p)) = stamp P p := by
  apply (stamped i _).mp
  rw [← WireSys.Emb.comp_app, ← WireSquare.seq_cut, (P.compare i).eq_cut]

theorem eligible_iff (d : D.Good) (p : (T.prod J).pred X) :
    Eligible L p ↔ ∃ a, stamp P a = p := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨r,rfl⟩ := ((d.scene o L .bare).good.shows p).mpr m
    suffices ∃ a, P.bottom.cut a = r by
      obtain ⟨a,rfl⟩ := this
      exact ⟨a,rfl⟩
    apply (P.wire_iff r).mpr
    intro i
    have k := (d.scene i L .bare).good
    obtain ⟨q,e⟩ := (k.shows _).mpr m
    have n : ((V D i L).bundle X).d q ≠ ⊥ := by rw [k.degree,e]; exact h i
    obtain ⟨s,rfl⟩ := Bundle.rational_iff_ratSub _ _ |>.mp (Bundle.d_ne_bot.mp n)
    refine ⟨s,(stamped i _).mpr ?_⟩
    erw [cash]
    exact e
  · rintro ⟨a,rfl⟩
    refine ⟨((d.scene o L .bare).good.shows _).mp ⟨_,rfl⟩, fun i => ?_⟩
    rw [← stamp_side P i, ← (d.scene i L .bare).good.degree, cash]
    exact Bundle.d_ne_bot.mpr (Bundle.rational_ratSub _ _)

theorem Venue.length [T.ProductLaws] (W) : len P.C (P.wire W) = len B.R.N W := by
  rw [← T.mass_prod J, ← (stamp P).mass_eq]
  exact ((len _).sb_top _).symm

/-- Simultaneously rational interval. The object, presentation `q`, and
isomorphism live directly in the common category. -/
theorem Common.interval (d : D.Good) (h : Common D)
    {x y : (T.prod J).pred X} (e : x ≤ y) (hx : Eligible L x) (hy : Eligible L y) :
    ∃ (U : P.C) (q : Sq (P.wire X) U), stamp P q.lo = x ∧ stamp P q.hi = y ∧
      ∃ W, len B.R.N W = 1 ∧ ∃ X', Nonempty (IsoA (U ⊗ₒ P.wire W) (P.wire X')) := by
  obtain ⟨a,rfl⟩ := (eligible_iff P d x).mp hx
  obtain ⟨b,rfl⟩ := (eligible_iff P d y).mp hy
  exact ⟨_, Sq.interval a b,
    congrArg _ (Sq.interval_lo ((stamp P).app_le_app.mp e)), congrArg _ (Sq.interval_hi a b),
    (h o L).stable P _⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
