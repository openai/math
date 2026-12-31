module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Charger
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestPaint
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
# Testing at the destination
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass


open Patchwork FullTest Supply Vacuum Emission Filter

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
  {p : Mount U} {K : Ac.{0}} [Tensor K]
  {T : Theme I} {x : Years K T}
  {m n : T.Records} {r : I → RateCard} {w : Fibres x}
  {vol : (Col → ℝ) → ℝ}

variable (z : p.Route x m)

abbrev destination : Bonus.Port K T := ⟨z.y, U, p.F, z.dst⟩

theorem endpoint (val : p.Valid) (r : I → RateCard) :
    Bare (z.dst.station U p.F) (hardware p r) where
  face := rfl
  rate i := (r i).pos
  support {A} ok := by
    have d := z.age_c.decks
    filter_upwards [d.heading.2, d.lane, ok.valid, ok.fits] with i k he hv hf
    have bound := k.supports hv hf
    have nm : ({p.c} : Deck U).last = p.c :=
      Finset.mem_singleton.mp (d.valid.last_mem d.nonempty)
    rw [he, nm] at bound
    change (p.a.shape.onSlots p.F.slots).supports _ at bound
    rw [val.shape] at bound
    intro c hc
    exact bound c (fun t => hc (Finset.mem_filter.mp t).1)

abbrev wax := z.y.scenery.stamp z.dst p.F

theorem wax_final : (wax z).Final (z.dst.station U p.F) :=
  z.age_c.scenery.final z.age_c.decks

structure Tasted (r : I → RateCard) : Prop where
  served (π) : Served (stock (destination z) π) (wax z) (hardware p r)
  torch (π) : (stock (destination z) π).Torch

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
