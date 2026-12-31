module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ignition
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Hull

/-!
# Licensed moves on a clear route

The angle criterion in terms of a composed physical specialization
simultaneously

* licenses the course tour, hence gives printed tickets;
* certifies reel validity for use on passive cuts;
* (with `Couture.Look`) makes it possible to reuse the move in
  triangles.

Keyed actors are the endpoint hypotheses; here the horizontal dress
is the source but the destination need not be horizontal. This
permits the same calculus for upgrade, for flight and for actual
width ingress.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

open WireSys Emission Filter Rush

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y Z : WireSys B.N} [Reamp.{0}]
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z' : UFrame K}
variable [Serre.Available.{0}]
variable {h : Hallway M g} {d : RankDress X.op M}
  {w : J → Look M Y} {p : Route I J X Y} {b : U.Branch V}

/-- Angle criterion. -/
theorem baked [RankQuotients.{0}] [TicketKit]
    {p : J → X.Spec Y}
    (a : g.costumer.On)
    (x : h.Keyed (h.look d))
    (y : ∀ᶠ j in V.f, h.Keyed (w j))
    (c : Crystal V (fun j => (w j).special.comp (p j).op)) :
    h.Baked d V w p := by
  have t : (h.tour d V w p).Permit V :=
    RankDress.course_permit _ _ _ _ _ _ _ _ _
      x.key (y.mono fun _ e => e.key) (y.mono fun _ e => e.seed) c
      (Tender.reel_works (Crystal.valid (RankDress.course_passive _ _ _ _ c)))
  have m : (h.tour d V w p).Open V :=
    ⟨t.license, a, h.shop.glaze, x.key.shiny, y.mono fun _ e => e.key.shiny⟩
  exact ⟨c, t, m, m.printed⟩

/-- Clear route gives era credentials. -/
theorem fire [RankQuotients.{0}] [TicketKit]
    (a : g.costumer.On)
    (x : h.Keyed (h.look d))
    (y : ∀ᶠ j in V.f, h.Keyed (w j))
    (c : Route.Clear p b w) :
    h.Done d b w p := by
  filter_upwards [c, b.eventually_iff.mp y] with i ci yi
  exact baked a x yi ci

theorem Done.clear (dne : h.Done d b w p) : Route.Clear p b w :=
  dne.mono fun _ e => e.crystal

/-- Era credentials suffice for ignition. -/
theorem Done.ignited (dne : h.Done d b w p) :
    (h.shift d b w p).Ignited (h.pass (fun _ => h.look d)) (h.pass w) where
  stable := dne.mono fun _ e => e.printed.stable
  replicate := dne.mono fun _ e => e.printed.replicates
  wide := dne.mono fun _ e Y' => by
    obtain ⟨_, r, -⟩ := e.warm.shine
    exact ⟨_, (r.rank _).trans (e.warm.on.aux ((h.year (h.look d)).bench.rank_nonneg Y'))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway
