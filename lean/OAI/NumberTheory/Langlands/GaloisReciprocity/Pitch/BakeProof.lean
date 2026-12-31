module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Kitchen
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BakeAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.API
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Stock
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Barrel.Froth

/-!
Bake on kitchens.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections Arith

namespace Kitchen

variable {B E : Base} {g : Geo}

private def mill (k : Kitchen B E g) (j) : Mill B.R E g k.κ j :=
  ⟨k.k,k.M,k.D,k.Q⟩

private lemma valid_mill [Ambient B.R] [B.Valid]
    {k : Kitchen B E g} {C} (h : k.Valid C) (j) : (k.mill j).Valid C where
  seat := h.seat
  use p := show p ∈ k.k.t.uses from h.uses.symm ▸ mem_univ p
  panes := h.panel
  span := h.span
  mount := h.mount
  deck := h.deck
  mantle := h.mantle
  spools := h.spools
  sound := h.sound
  sky := h.sky
  views := h.views
  titles := h.titles
  regular := h.format.regular _
  energy := h.format.energy _

end Kitchen

public theorem ovenBake_of [Gr.API] [Base.HaveRelay] [Fwd.Stock] : Oven Bake := by
  intro B E _ _ _ _ _ I U s g k C hu _ hp h
  have := hu.ci
  refine Barrel.bake (R := B.R) (E := E) fun r hr => ?_
  exact Barrel.exists_barrel (fun i => (k i).mill (r.J i)) hp
    (fun i => Kitchen.valid_mill (h i) _) hr

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
