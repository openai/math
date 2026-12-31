module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Spotlight

/-!
# At a perch

A family of readings on a chamber's book. Every price of a served
menu is reached on the dot: no further refinement alters the reading.
This gives compatibility with the whole finite/refined formulation.

The payoff is by no means just eventual equality of their lift price
germs; the actual prices are constant where payable.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook

open _root_.Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
  {b : A.ChartBook σ}

structure Perch (p : Set b.Spot) : Prop where
  frequent : ∃ᶠ s in b.season, s ∈ p
  climbs {s s' : b.Spot} : s ∈ p → s' ∈ p →
    ∀ (i : (b.quote _ s.active).Leg (b.quote _ s'.active) Eq LinearMap.id),
      (Chord.refl ..).Reserved (b.booking s.rig) (b.booking s'.rig) i.map →
      ∀ t, (b.q s.rig).dir.Eligible t → s'.meter.eval (i.hom.script t) = s.meter.eval t

structure Roosts (p : Set b.Spot) (U : Ultrafilter b.Spot) : Prop where
  high : (U : Filter b.Spot) ≤ b.season
  here : ∀ᶠ s in (U : Filter b.Spot), s ∈ p

namespace Perch

variable {p : Set b.Spot} (h : Perch p) (g : b.Scaffold) {U : Ultrafilter b.Spot}
  (u : Roosts p U) {s : b.Spot} (hs : s ∈ p)

include h

lemma exists_roost : ∃ U, Roosts p U := by
  have := frequently_mem_iff_neBot.mp h.frequent
  obtain ⟨a,b⟩ := le_inf_iff.mp (Ultrafilter.of_le (b.season ⊓ principal p))
  exact ⟨_,a,le_principal_iff.mp b⟩

include g u hs

/-- The fare paid at this spot by any serving of the menu is already
the bill for the whole price. -/
theorem now_menu {w : A.Offer σ} {P : A.D.Batch} {r : Finset ℤ} {k : ℤ}
    (v : w.Valid b) (m : w.Menu P r k) (e : AfterFine A.D w.CanTest)
    (a : w.House P r k b s.active) (c) :
    Now U (w.fare b (P.step c)) (Offer.plate a c s.meter.eval) := by
  rw [m.printed_germ v g e c]
  apply now_of u.high
  apply tendsto_const_nhds.congr'
  have high : Tendsto Spot.rig (U : Filter b.Spot) atTop :=
    ChartBook.high.mono_left u.high
  filter_upwards [u.here, high.eventually (g.reserved s.active)] with s' hs' r'
  obtain ⟨i,d⟩ := r' s'.active
  let a' : w.House P _ k b s'.active := fun t => (a t).lift i d
  have fee : Offer.plate a' c s'.meter.eval = Offer.plate a c s.meter.eval := by
    unfold Offer.plate
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [a']
    rw [Dock.load_lift, h.climbs hs hs' i d _ (a t).eligible]
  exact ((m.see v a' s'.meter c).trans fee).symm

end Perch


/-! Controlling the climbs by bookings. -/

variable {X Y : A.Rig}

/-- An available climb. -/
structure Rung (b : A.ChartBook σ) {X Y} (x : b.shelf.Active X) (y : b.shelf.Active Y) where
  leg : (b.quote X x).Leg (b.quote Y y) Eq LinearMap.id
  reserved : (Chord.refl ..).Reserved (b.booking X) (b.booking Y) leg.map

namespace Rung

variable {x : b.shelf.Active X} {y : b.shelf.Active Y}

def join {Z} {z : b.shelf.Active Z} (i : b.Rung x y) (j : b.Rung y z) : b.Rung x z :=
  ⟨i.leg.thenEq j.leg, i.reserved.thenEq j.reserved⟩

lemma booked (i : b.Rung x y) :
    (b.booking X).atRig Y i.leg.map.fee := by
  have r : (b.booking Y).atRig Y LinearMap.id :=
    ⟨.refl _, by rw [Rig.Arrow.transplant_refl]; rfl⟩
  obtain ⟨lift⟩ := i.reserved.pass True.intro
  exact lift r

variable [ScanAPI R]

omit [Finite σ] in
lemma uniq_booking (b : A.ChartBook σ) (a : A.Body) (X) :
    (b.booking X).Unique := by
  rintro Y _ _ ⟨i,rfl⟩ ⟨k,rfl⟩
  have l := i.reads.uniq k.reads Y.cell.holds.valid X.cell.holds.valid (i.unit.trans k.unit.symm)
  have e : i.map = k.map :=
    a.uniq_rise (Y := Y.cell) X.M X.nice.toPolarized l
  cases i; cases k; cases e; rfl

lemma unique_map (a : A.Body) (i k : b.Rung x y) : i.leg.map = k.leg.map :=
  Counter.Map.ext (i.leg.base.trans k.leg.base.symm)
    (uniq_booking b a X i.booked k.booked)

end Rung

lemma Scaffold.reaches (g : b.Scaffold) (x : b.shelf.Active X) :
    ∀ᶠ Y : A.Rig in atTop, ∃ y : b.shelf.Active Y, Nonempty (b.Rung x y) := by
  filter_upwards [g.active,g.reserved x] with Y y r
  obtain ⟨i,h⟩ := r y
  exact ⟨y,⟨i,h⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
