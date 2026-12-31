module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Swing
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet

/-! # Sponsoring peer zigzags -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F G : Face} {m n : f.records I}
variable {c d : Seal.Mode}
local notation "X" => f.bare U F m c
local notation "Y" => f.bare U G n d
variable {a : (f.bare U F m c).Scope} {b : (f.bare U G n d).Scope}

open _root_.CategoryTheory Cuisine
namespace StarFinder

abbrev trail (p q : (X).Token) :=
  (X).label p = (X).label q ∧ (X).wt p = (X).wt q ∧
    ∃ u : p ⟶ q, IsIso ((X).test.gen.map u)

lemma trail_invariant {p q : (X).Token}
    (h : Relation.EqvGen trail p q) :
    (X).w p = (X).w q ∧ (X).wt p = (X).wt q := by
  induction h with
  | rel p q e =>
    exact ⟨((X).edict.ok_iff.mp p.ok).approaches.supports.extend_pack.symm.trans
      ((congrArg _ e.1).trans ((X).edict.ok_iff.mp q.ok).approaches.supports.extend_pack),
      e.2.1⟩
  | refl => exact ⟨rfl,rfl⟩
  | symm _ _ _ e => exact ⟨e.1.symm,e.2.symm⟩
  | trans _ _ _ _ _ e l => exact ⟨e.1.trans l.1,e.2.trans l.2⟩

variable [Db.Law] (g : StarFinder f U F m c)
include g

lemma single {w} {i j : (X).all.Eye} (u : i.w = w) (v : j.w = w)
    (e : i.p ⟶ j.p) (k : IsIso ((X).test.gen.map e)) :
    ∃ δ, Swing w i j δ :=
  have h : Glance i j (peerEdge i j e) := ⟨e,k,rfl⟩
  ⟨(g.wick h).iso.iso,.edge u v h⟩

lemma chase {w : Qty} {p q : (X).Token} (h : Relation.EqvGen trail p q)
    (i j : (X).all.Eye) (ei : i.p = p) (ej : j.p = q) (u : i.w = w) (v : j.w = w) :
    ∃ δ, Swing w i j δ := by
  induction h generalizing i j with
  | rel p q e =>
    subst p; subst q
    obtain ⟨a,l⟩ := e.2.2
    exact g.single u v a l
  | refl p =>
    obtain rfl : i = j := Objective.Scope.Eye.ext (ei.trans ej.symm)
    exact g.single u v (𝟙 _) (by erw [(X).test.gen.map_id]; infer_instance)
  | symm _ _ _ z =>
    obtain ⟨_,t⟩ := z _ _ ej ei v u
    exact ⟨_,t.symm⟩
  | trans p r q e _ s t =>
    subst p; subst q
    have d := trail_invariant e
    have o : (X).all.Allows ((X).w r) ((X).fee r) := by
      rw [← d.1]; exact ⟨i.ok.live,trivial⟩
    let l : (X).all.Eye := ⟨r,d.2.symm.trans i.rank,o⟩
    have hw : l.w = w := d.1.symm.trans u
    obtain ⟨_,x⟩ := s i l rfl rfl u hw
    obtain ⟨_,y⟩ := t l j rfl rfl hw v
    exact ⟨_,x.trans y⟩



variable [Bare.Hand] [Forge.BurstLaw] [OpenWater] [KeystoneLaw] [Upper.Theorem]

/-- Existence actually independent of g (any StarFinder will see any Swing). -/
lemma swings {p s d} (age : (f.years I).Age U p s d F m)
    {w} {i j : (X).all.Eye} (u : i.w = w) (v : j.w = w) :
    ∃ δ, Swing w i j δ := by
  have a := (KeystoneLaw.kept age.keystone).flat
  exact g.chase (Upper.Theorem.pioneer a.basic a.turns i.p j.p
    (congrArg F.pack (u.trans v.symm)) (i.rank.trans j.rank.symm)) i j rfl rfl u v


end StarFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
