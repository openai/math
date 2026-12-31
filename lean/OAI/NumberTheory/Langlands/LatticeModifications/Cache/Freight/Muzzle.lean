module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem

/-! Mute irrelevant starter. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine Tide

def Muzzle (s t : PIT.Station I) := ∃ w, {s with starts := w} = t

variable {s t : PIT.Station I} {x : Qty} {p : Batch M.N} {L : Lamps M}

namespace Muzzle
variable (h : Muzzle s t)
include h

theorem symm : Muzzle t s := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,rfl⟩

theorem shoal (a : Shoal s x p) : Shoal t x p := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨⟨y,⟨a,b,c,d⟩,e⟩,f,g⟩ := a
  exact ⟨⟨y,⟨a,b,c,d⟩,e⟩,f,g⟩

theorem swarm (a : Swarm s x p) : Swarm t x p :=
  let n := h.shoal a.toShoal
  by
    obtain ⟨_,rfl⟩ := h
    exact ⟨n,a.white,a.markers⟩

theorem calories {v} (a : Calories s L v) : Calories t L v := by
  have back := h.symm
  obtain ⟨_,rfl⟩ := h
  exact ⟨a.pad,a.scale,a.pos, fun p => a.iff (back.shoal p)⟩

theorem marked {D : Type} {r : Sheet M.N D} {m} (a : Marked s m r) : Marked t m r := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨⟨a.approaches,a.allowed,a.term⟩, ⟨a.regular.spare,a.regular.regular⟩,
    a.badge,a.mass⟩

theorem swell {y m c} (a : Swell M s x p y m c) : Swell M t x p y m c := by
  have n := h.marked a.marked
  obtain ⟨_,rfl⟩ := h
  exact ⟨n,a.white,a.mass⟩

theorem spray {Y} (a : Spray s x Y) : Spray t x Y := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨a.allowed,a.spare,a.width,a.nonneg,a.supports,a.steps,a.early⟩

theorem hardy {q} {f : Tape M p q} (a : Hardy s L f) : Hardy t L f := by
  have back := h.symm
  obtain ⟨_,rfl⟩ := h
  obtain ⟨A,b,k⟩ := a
  exact ⟨A,b,fun e => k (back.spray e)⟩

theorem neutral {q} {f : Tape M p q} (a : f.Neutral s L) : f.Neutral t L := by
  obtain ⟨_,rfl⟩ := h
  exact a

