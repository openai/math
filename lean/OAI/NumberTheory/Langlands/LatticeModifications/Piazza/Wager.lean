module

public import OAI.NumberTheory.Langlands.LatticeModifications.Piazza.View
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Ignition
import OAI.NumberTheory.Langlands.LatticeModifications.Piazza.Wider
import OAI.NumberTheory.Langlands.LatticeModifications.Piazza.Cell.Cellar
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee.Widen

/-!
# Widening criterion at Trace

Comparison of order prices across any two palettes.
In particular the `OrdLE` premises for the `Referee.Wider` predicate.
Crucially we're pricing at widths in the narrower palette, possibly
with **zero** components at colors present in the larger.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Piazza

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}
  {s : Foyer P I} {D : Daylight S} {r : Reservoir} {c : Census}
  {K : Set S.clock.Color} {j : ℕ}
  {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g}
  {v : ι → S.FanMap} {o : ι → Ribbon P.out S}
  [Fintype ι] [Serre.Available.{0}]
  (law : Law W D r) (ig : Ignition D r c s.wa)
  (h : s.Brace D r K j bare M v o)
include law ig h

variable {bare' : Pantry g} {K' : Set S.clock.Color}
  {o' : ι → Ribbon P.out S} {y : ℚ}

/-- Change of approval, same palette. -/
private lemma change_price (k : s.Brace D r K' j bare' M v o') (hy : 0 ≤ y) :
    ∀ᶠ x in XP.highSum s.G, ∀ t, OrdLE s.station x (s.slit (Finset.univ.sup o) y t) (s.slit (Finset.univ.sup o') y t) := by
  have w : Watch s.wa P.t s.G P.face s.deck s.m s.width :=
    ⟨⟨h.act.sub, h.viable.fits, h.act.under, h.act.covers⟩, h.act.wide, h.act.ok⟩
  filter_upwards [law.split h hy, law.split k hy,
    eventually_all.mpr fun i => XP.highSum_live s.G ((M i).rate_pos D K) hy,
    eventually_all.mpr fun i => XP.highSum_live s.G ((M i).rate_pos D K') hy]
    with x ih ik lh lk t
  refine Cell.push _ (Cell.trans ih.right (Cell.trans (Cell.meet_mono ?_ _) ik.left))
  exact fun i => (k.clear i).quoin (h.clear i) ig w (fun _ _ => le_rfl) (lk i) (lh i)

/-- Across widening. -/
theorem wager {G : Face} (sub : s.G ⊆ G) (slots : s.G.slots = G.slots)
    (k : Foyer.Brace {s with G} D r K' j bare' M v o') (hy : 0 ≤ y) :
    ∀ᶠ x in XP.highSum s.G, ∀ t,
      OrdLE s.station x (s.slit (Finset.univ.sup o) y t) (s.slit (Finset.univ.sup o') y t) ∧
      OrdLE s.station x (s.slit (Finset.univ.sup o') y t) (s.slit (Finset.univ.sup o) y t) := by
  obtain ⟨_,a,w⟩ := share h ig.fuel
  obtain ⟨_,b⟩ := w G slots k.act.covers
  have le := XP.highSum_mono sub slots
  let s' := {s with G}
  filter_upwards [change_price law ig h a hy, change_price law ig a h hy,
    (change_price (s := s') law ig b k hy).filter_mono le,
    (change_price (s := s') law ig k b hy).filter_mono le]
    with x ha ah bk kb t
  have narrow {A B : Plate s.lamps} (r : OrdLE s'.station x A B) : OrdLE s.station x A B :=
    fun _ _ ord => r _ _ (WhFull.Referee.ordMark_widen ord sub slots s'.station.starts)
  exact ⟨Cell.trans (ha t) (narrow (bk t)), Cell.trans (narrow (kb t)) (ah t)⟩

end Piazza
end OAI.NumberTheory.Langlands.LatticeModifications
