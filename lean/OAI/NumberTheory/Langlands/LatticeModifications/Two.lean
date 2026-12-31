module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.LanderPostage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pairing
import OAI.NumberTheory.Langlands.LatticeModifications.SlotSplit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.WordRadius
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Modulus

/-!
# Two-slot shooting
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace PIT

open Supply Filter

variable {I : Type} {s : Station I}

lemma markBounded_of_bright {M : Machine I} {p : Lamps M} {vol}
    (h : Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) vol) :
    s.MarkBounded M := by
  intro x
  obtain ⟨R,hR⟩ := s.words x
  obtain ⟨C,_,hC⟩ := h.rank_bound R
  use C
  intro A m w
  filter_upwards [hC,hR A m w.toMark] with i hi hw
  exact (div_le_iff₀ ((s.s i).unit_pos _)).mpr (hi _ _ hw)

lemma Aboard.dial {M : Machine I} {p : Lamps M} (h : Aboard s p) (k : Dials I)
    (v : (s.dial k).Adjusted) : Aboard (s.dial k) p where
  toAdjusted := v
  furnished := h.furnished
  bound := h.bound
  positive := h.positive
  full := h.full

private lemma opens_slotSplit {M : Machine I} {i : I} {r t}
    (h : (M.book i).SlotSplit (s.K i).tokens) (b : Bisects s r t) :
    Slots.Opens M s r t i := by
  intro A hA hs
  have d : Disjoint (A.onSlots r).slots (A.onSlots t).slots := by
    rw [Tokens.slots_onSlots,Tokens.slots_onSlots]
    exact b.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
  exact h ⟨Tokens.disjoint_of_slots d,b.union hs⟩ hA d

end PIT

open scoped Ac in
private lemma sameIso {K : Ac} {X Y X' Y' : K} {f : Mor X Y} {g : Mor X' Y'}
    (h : ArrowEq f g) : g.IsIso → f.IsIso := by cases h; exact id

namespace Lander

open CategoryTheory.Langlands

open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {D : Vox R p C} {x : Tape P D}


open PIT

/-- Pairing after dialing by any knobs with slot restriction. Width
may be very small. -/
def Shooting.Two (a : Shooting x U y) : Prop :=
  ∀ {g} (k : Dials I) {r t}, a.d.Covers g → ((a.station g).dial k).Slotted →
    Bisects ((a.station g).dial k) r t →
    (g.onSlots r).Nonempty → (g.onSlots t).Nonempty →
    a.h.Paired ((a.station g).dial k) r t

theorem Shooting.Wages.two [Dust.ChartKit] {a : Shooting x U y} {H : Fleet R p}
    {Pch dimmer f} {q : Fuel}
    (v : a.Wages H Pch dimmer f) (z : a.Booked f)
    (warm : P.Warm q) (season : Terrain.Season U f a.T) :
    a.Two := by
  intro g k r t cover slot bis left right
  -- Bright after changing the view width to one for Age.
  have h := warm.hearth season (e := fun _ => 1) (.of_forall fun _ => le_rfl)
  have a1 {g} := (h.lights z.under z.winter z.ok (g := g))
  have age := a1 (left.mono (g.onSlots_subset _)) cover
  have both u (h : (g.onSlots u).Nonempty) :
      (((a.station g).dial k).onSlots u).wild.MarkBounded (a.run.years.machine a.m) := by
    obtain ⟨_,p⟩ := (a1 h fun c hc => (g.onSlots_subset _).trans (cover c hc)).bright
    exact markBounded_of_bright p
  refine ⟨.of_forall (fun i => (v.ground.sleeve i).valid),v.deep,
    .of_forall (fun i => (v.ground.sleeve i).closed),slot,bis,?_,both _ left,both _ right⟩
  filter_upwards [age.sound] with i hi
  refine opens_slotSplit ?_ bis
  intro A B C hab hc d
  have v := warm.ready.valid _ hi
  exact sameIso ((Book.grade_spec (Dust.ChartKit.weaveBook hi.names v.signed)).2.mul hab hc)
    (Tray.slotSplit hi.names v.signed_sep hab hc d)

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
