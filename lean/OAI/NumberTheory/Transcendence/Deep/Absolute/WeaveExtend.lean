module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveCoeff
public import OAI.NumberTheory.Transcendence.Geo.Deligne.ExtendPair
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Descent
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-! Extension from SNC, for series with operations. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Weave

open Deligne AlgebraicGeometry Arith.Local

universe u v

variable {p : ℕ} [Fact p.Prime]

abbrev Sn (p : ℕ) [Fact p.Prime] := SNC (Qpbar p)

abbrev Series.extend (P : Series (Sn p)) : Series (Sch p) :=
  fun L => Deligne.extend (P L)

variable {P : Series.{u} (Sn p)} {Q : Series.{v} (Sn p)}

abbrev Series.Map.extend (t : P.Map Q) : P.extend.Map Q.extend :=
  fun L => extendMap (t L)

abbrev Actions.extend (a : Actions snBC P) : Actions schBC P.extend where
  res h g := extendOver _ (a.res h g)
  cup L := extendPair (a.cup L)

lemma Preserves.extend {a : Actions snBC P} {b : Actions snBC Q} {t : P.Map Q}
    (ht : Preserves a b t) :
    Preserves a.extend b.extend t.extend where
  res h g := Cx.NatX.ext fun X =>
    extendOver_square (a.res h g) (b.res h g) (t _) (t _)
      (fun W => congrArg (fun s => Cx.NatX.app s (Opposite.op W)) (ht.res h g)) X.unop
  cup L := extendPair_maps (ht.cup L)

abbrev Series.unit (R : Series (Sch p)) : R.Map R.restrict.extend :=
  fun L => fullUnit (R L)

lemma Actions.unit {R : Series (Sch p)} (a : Actions schBC R) :
    Preserves a a.restrict.extend R.unit where
  res h g := (extendOver_fullUnit (a.res h g)).symm
  cup L := extendPair_fullUnit (a.cup L)

variable {F G : Series.{1} (Sch p)} {a : Actions schBC F} {b : Actions schBC G}
    {C : Fam p} {c : Ops C}

/-- Extend a comparison across a quasi-isomorphism. -/
lemma Good.across {R : F.coh.Rel C} (h : Good a.ops c R)
    {t : F.Map G} (ht : Preserves a b t) (q : ∀ L, (t L).Qiso) :
    Good b.ops c
      (fun L X i y z => ∃ x, cohMap t L X i x = y ∧ R L X i x z) :=
  (ht.morph.inv (fun L X i => X.qiso_cohNat (fun _ => q L _) i)).comp h

lemma Good.ascend [RatioBlowup] [ValDensity]
    {R : F.coh.Rel C} (h : Good a.ops c R)
    (mv : ∀ L, MV (F L)) (hf : ∀ L, Cx.BoundedBelowF (F L)) :
    Good a.restrict.extend.ops c
      (fun L X i y z => ∃ x, cohMap F.unit L X i x = y ∧ R L X i x z) :=
  h.across a.unit (fun L => (mv L).qiso_fullUnit (hf L))

end OAI.NumberTheory.Transcendence.Deep.Weave
