module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dais.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Premium
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Mast.ABI

/-!
# Entry into a horizontal station

Geometry, palette, appointment, and mask contact => the **ticket**:
one recipe qualifies `Serves` uniformly in marker window. We can enter
the exchange process on actual plaques as soon as we're paid the pulses.
`Premium` when keeping the broad X palette and `Fares` when keeping
both; `Serves` even when dropping inventory.

This file works directly from `Bond` and `Punch` or, under `Mast`,
the cofinal contact criterion (localized as needed).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray Plaza

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  {D : Daylight S} {r : Reservoir}

namespace Slam

lemma Event.Safe.play_fair {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
    {s : Slate S} {e : Event s g} {salon : Salon g} {a : ℚ}
    (safe : e.Safe D) (d : Drop s) (stock : salon.Stock r)
    (sparks : salon.flare.Sparks)
    (mem : a ∈ Set.Ioo 0 (salon.pantry.rate D s.zone))
    (f : Face) (sub : d.pair.face ⊆ f) :
    (e.room d salon a).Fair D r f where
  sky := safe.play_sky d f sub
  harmonious :=
    have G := safe.slate.cove safe.cusp 0
    ⟨stock, G.pins, G.belt, fun i _ => ⟨i, rfl⟩, zero_lt_one, mem.1, mem.2⟩
  rainbow := d.lit e safe
  sparks := sparks

end Slam

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
  {I : Type} {U : UFrame I}

namespace Dais.Topic

variable (q : Topic W)

/-- Geometry and appointment do not fix window choices. -/
structure Window (D : Daylight S) (r : Reservoir) (s : Salon q.g) (a : ℚ) : Prop where
  stock : s.Stock r
  sparks : s.flare.Sparks
  mem : a ∈ Set.Ioo 0 (s.pantry.rate D q.s.zone)

theorem has_window (D : Daylight S) {s : Salon q.g}
    (stock : s.Stock r) (sparks : s.flare.Sparks) : ∃ a, q.Window D r s a :=
  let ⟨a, ha⟩ := exists_between (s.pantry.rate_pos D q.s.zone)
  ⟨a, stock, sparks, ha⟩

lemma sub_facet (b : Bool) : (q.θ.site q.t).side b ⊆ q.Facet := by
  cases b
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

lemma cove (safe : q.e.Safe D) (b : Bool) :
    Cove q.g q.s.zone q.t ((q.θ.site q.t).side b)
      (if b then q.θ.pair.y else q.θ.pair.x) := by
  cases b
  · exact (safe.slate.cove safe.cusp 0).mono q.ribbon.subG
      ⟨_, q.θ.left.property⟩
  · exact (safe.slate.cove safe.cusp 1).mono q.ribbon.subF
      ⟨_, q.θ.right.property⟩

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

/-- The seams fix all flavors of Recipe definitionally. -/
abbrev Recipe (i : q.Pad U) :=
  Cuisine.Recipe U ((q.P.seat.years I).lamp i.data) (Anchor.Plaque S)

abbrev station (s : Salon q.g) (a : ℚ) (i : q.Pad U) (R : q.Recipe i) :
    Plaza.Station W U :=
  ⟨q.P, q.g, q.e.room q.ribbon s a, i, R⟩

/-- One recipe for all salon/aperture choices. -/
structure Ticketed (D : Daylight S) (r : Reservoir) (C : Worth.Patch S)
    (i : q.Pad U) (R : q.Recipe i) : Prop where
  serves {s a} : q.Window D r s a → (q.station s a i R).Serves D r C
  license : q.Licensed D

variable {q} {i : q.Pad U} {R : q.Recipe i}
    {s : Salon q.g} {a : ℚ} {C : Worth.Patch S}

theorem Licensed.site (h : q.Licensed D)
    (rank : q.Rank i) (R : q.Recipe i) (w : q.Window D r s a) :
    (q.station s a i R).Site D r where
  fair := h.safe.play_fair q.ribbon w.stock w.sparks w.mem _ h.fits
  viable := h.viable
  attained := h.attain
  apt := (q.apt_iff_rank i).mpr rank
  ci := q.ci rank

theorem Licensed.ticketed (h : q.Licensed D) (r : Reservoir)
    (bond : q.P.Bond q.t q.θ 1 U {i.card} i.data R C)
    (punch : Pair.Illum.Punch (f := W.hall.globe q.P.seat.dress) q.θ.pair U
      i.data R (q.θ.high 1).Wide) :
    q.Ticketed D r C i R where
  serves w := ⟨⟨h.site bond.rank _ w, bond⟩, punch⟩
  license := h

/-- Mask activated at our appointment, window still free. -/
theorem Licensed.entry (h : q.Licensed D) (mast : Stay.Mast W D)
    (r : Reservoir) (rank : q.Rank i)
    (cofi : q.P.Cofi q.t q.θ 1 U i.data C) :
    ∃ R, q.Ticketed D r C i R := by
  let := q.ci rank
  obtain ⟨_, bond, punch⟩ := (mast.cofi_iff h.scene h.attain rank).mp cofi
  exact ⟨_, h.ticketed r bond punch⟩


open AG AG.Space

abbrev roster (q : Topic W) := q.P.l.roster Unit

variable [ChowBM q.roster.k] [Biv (Space q.roster.k)] [Good (pt q.roster.k)]
  [AG.Orientation q.roster.k]
  [MarkActionLaws q.roster.p q.roster.k q.roster.n q.roster.E]
  [ChainOrientation q.roster.p q.roster.k q.roster.n q.roster.E]
  [TileOrientation q.roster.p q.roster.k q.roster.n q.roster.E]
  [WTProgram q.roster] [ChartChow q.roster.k]

theorem Ticketed.premium (h : q.Ticketed D r C i R)
    (w : q.Window D r s a) (f : s.flare.Festival r)
    (fullX : q.θ.pair.fy = q.s.G 1) :
    (q.station s a i R).Premium D r C where
  toServes := h.serves w
  festival := f
  basisX := by
    change q.p.CoversPanel q.θ.pair.fy
    rw [fullX]
    exact h.license.safe.slate.basis q.g 1

theorem Ticketed.fares (h : q.Ticketed D r C i R)
    (w : q.Window D r s a) (f : s.flare.Festival r)
    (fullX : q.θ.pair.fy = q.s.G 1) (fullY : q.θ.pair.fx = q.s.G 0) :
    (q.station s a i R).Fares D r C where
  toPremium := h.premium w f fullX
  basisY := by
    change q.p.CoversPanel q.θ.pair.fx
    rw [fullY]
    exact h.license.safe.slate.basis q.g 0

end Dais.Topic

end OAI.NumberTheory.Langlands.LatticeModifications
