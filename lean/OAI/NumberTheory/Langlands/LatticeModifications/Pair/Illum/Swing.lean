module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Peer
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Blip

/-! # Peering by literal arrows -/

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

abbrev peerEdge (i j : (X).all.Eye) (g : i.p ⟶ j.p) : Mor i.raw j.raw :=
  (X).fol.roll.map (X).root g

def Glance (i j : (X).all.Eye) (d : Mor i.raw j.raw) :=
  ∃ g, IsIso ((X).test.gen.map g) ∧ d = peerEdge i j g

abbrev Swing (w : Qty) (i j : (X).all.Eye) (δ : IsoA i.raw j.raw) :=
  Tide.Route Objective.Scope.Eye.raw Glance (fun k => k.w = w) i j δ

namespace StarFinder
variable [Db.Law] (g : StarFinder f U F m c)

abbrev Wick (i j : a.Eye) (e : Mor i.raw j.raw) :=
  Wheel (g.focus.Γ i.p) (g.focus.Γ j.p) (g.snap i) (g.snap j) e

lemma wick {i j} {d} (w : Glance i j d) : g.Wick i j d := by
  obtain ⟨u,h,rfl⟩ := w
  refine ⟨g.focus.adj (asIso ((X).test.gen.map u)),?_⟩
  rw [← g.focus.observe _ u rfl]
  exact g.ready.beam (X).root u i.live j.live

lemma swing {w i j δ} (h : Swing w i j δ) : g.Wick i j δ.hom := by
  induction h with
  | edge _ _ e => exact g.wick e
  | symm _ h => exact h.back
  | trans _ _ h e => exact h.seq e

end StarFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
