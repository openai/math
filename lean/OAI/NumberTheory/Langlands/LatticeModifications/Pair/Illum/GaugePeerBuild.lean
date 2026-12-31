module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeerBase
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shallow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.GaugePeerPioneer

/-! # From cheap Pioneer to induced peers -/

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

namespace StarFinder

variable {cheap : Addr I → Prop}

lemma ofPath {p q : (X).Token} (h : SwitchPath (X).edict cheap p q) : Relation.EqvGen trail p q := by
  induction h with
  | edge _ _ _ _ u v _ k => exact .rel _ _ ⟨u,v,_,k⟩
  | symm _ h => exact .symm _ _ h
  | trans _ _ h t => exact .trans _ _ _ h t

variable [Db.Law] (g : StarFinder f U F m c)
include g

lemma route {w : Qty} {p q : (X).Token} (h : SwitchPath (X).edict cheap p q)
    (i j : (X).all.Eye) (ei : i.p = p) (ej : j.p = q) (u : i.w = w) (v : j.w = w) :
    ∃ δ e, Routed cheap w i j δ e := by
  induction h generalizing i j with
  | edge p q P Q _ _ a l =>
    subst p; subst q
    have h : Glance i j (peerEdge i j a) := ⟨a,l,rfl⟩
    have l : IsIso ((X).test.gen.map a) := l
    refine ⟨(g.wick h).iso.iso,asIso ((X).test.gen.map a),.edge u v P Q _
      ((X).edict.program.go_rep a) ?_ ?_⟩
    · rw [Program.arrow_rep]; rfl
    · rw [Program.arrow_rep]; rfl
  | symm _ z =>
    obtain ⟨_,_,t⟩ := z _ _ ej ei v u
    exact ⟨_,_,t.symm⟩
  | @trans p r q e _ s t =>
    subst p; subst q
    have d := trail_invariant (ofPath e)
    have o : (X).all.Allows ((X).w r) ((X).fee r) := by
      rw [← d.1]; exact ⟨i.ok.live,trivial⟩
    let l : (X).all.Eye := ⟨r,d.2.symm.trans i.rank,o⟩
    have hw : l.w = w := d.1.symm.trans u
    obtain ⟨_,_,x⟩ := s i l rfl rfl u hw
    obtain ⟨_,_,y⟩ := t l j rfl rfl hw v
    exact ⟨_,_,x.trans y⟩

open Objective.Scope

lemma induced [Bare.Hand] [Forge.BurstLaw] [OpenWater] [RoofLaw]
    {p s d} (age : (f.years I).Age U p s d F m)
    (z : Subsidy (X).edict cheap)
    {a : (f.bare U F m c).Scope} (i j : a.Eye) (P : cheap (addr i.p)) (Q : cheap (addr j.p))
    (w : i.w = j.w) :
    ∃ r : g.Peers i j, r.Induced cheap := by
  obtain ⟨δ,e,h⟩ := g.route (z.path age.keystone P Q (congrArg F.pack w) (i.rank.trans j.rank.symm))
    (widen a.top i) (widen a.top j) rfl rfl rfl w.symm
  exact ⟨⟨δ,h.swing,g.skates (easyPool age h.swing),g.focus.adj e,h.base g⟩,e,h,rfl⟩

end StarFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
