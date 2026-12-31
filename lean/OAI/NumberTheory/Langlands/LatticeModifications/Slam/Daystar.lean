module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Event
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Rainbow
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vineyard.Site

/-!
# Aperture clearance at stationary pair terrain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Filter
open scoped _root_.Topology


open Filigree Clearance Anchor Supply Moray
open ArithmeticShtukas Choreo Latitude

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {s : Slate S} {g : Rise l Unit}

abbrev Slate.zone (s : Slate S) := Set.range s.X

/-- Reference shift. Definitionally the displacement of relative colors
from `(s.t g).sched` to `Schedule.prefab r s.X`, as for `Solo.Donor.fits_single`. -/
lemma relative_displacement (r : S.Leg → ℝ) (x : S.clock.Color) :
    S.clock.shift (-0) x - S.clock.shift (-r) x = S.clock.shift r 0 := by
  rw [neg_zero, ClockData.shift_zero]
  ext
  simp [ClockData.shift_apply, ClockData.extend_neg]

namespace Event

variable (e : Event s g)

/-- No dependency on the salon here; only on donor and slate.
Even the site's `K` is independent of the event parameters. -/
abbrev site (salon : Salon g) (a : ℚ) : Plaza.Vineyard g :=
  ⟨s.t g, e.θ, s.zone, salon, a⟩

structure Safe (D : Daylight S) : Prop where
  slate : Polished s (g.y ()) p
  cusp : Cusp g
  sky (f) (sub : s.pair.face ⊆ f) :
    e.θ.Sky D (⟨pure ()⟩ : UFrame Unit) f (fun _ => s.t g) (s.t g)

variable {e} {D : Daylight S}

lemma Safe.rainbow (h : e.Safe D) : Sponge.Rainbow (s.t g) e.θ := by
  obtain ⟨i, ok⟩ := h.slate.twin 0 1
  exact .of_equiv i (fun _ => rfl) ok

end Event


lemma rat_high (x : ℝ) : ∀ᶠ r : ℚ in atTop, x < r := by
  obtain ⟨q, h⟩ := exists_rat_gt x
  filter_upwards [eventually_ge_atTop q] with r hr
  exact h.trans_le (Rat.cast_le.mpr hr)

theorem event_daily (D : Daylight S)
    (sl : Polished s (g.y ()) p) (cg : Cusp g)
    (panels : Nonempty S.clock.Panel) (dim : ∀ k, 0 < S.clock.dim k)
    {w : S.clock.Panel → ℝ} (swift : S.clock.Spans p ((g.y ()).order false) s.z w)
    {n : Cradle l (g.y ())} (spun : n.nest.Spun) :
    ∃ d, ∀ᶠ r in atTop, ∀ᶠ C in atTop, (⟨n, w, d, ⟨r, C⟩⟩ : Event s g).Safe D := by
  obtain ⟨d, ok, st, mi, low⟩ := venue_fee (g := g) (f := s.pair.face)
    (fun i _ => sl.dye i) swift.native.pos
  obtain ⟨u, hu⟩ := ok.priceSheet
  use d
  filter_upwards [eventually_gt_atTop 1, rat_high u.gmin, rat_high (D.horizon n.ref d.K d.σ)]
    with r rp hi day
  filter_upwards [eventually_gt_atTop 1, rat_high (2 * (r : ℝ) / d.σ)] with C cp fee
  have order : Ordered d ⟨r, C⟩ :=
    ⟨rp, cp, u, hu, zero_lt_one.trans rp, zero_lt_one.trans cp, hi.le, (div_lt_iff₀ ok.pos).mp fee⟩
  refine ⟨sl, cg, fun f sub => ?_⟩
  have fit := sl.fit cg f
  refine
    { panels, dim, ordinary := cg.ordinary (), spun
      pair := sl.pair
      sub, fit
      climate := fit.legal.climate (.of_forall fun _ => rfl)
      fits := .of_forall fun _ => fit
      sync := .of_forall fun _ => ⟨(sl.color _).trans (sl.color _).symm, rfl⟩
      mild := mi
      strict := st
      velocity := ⟨?_, low⟩
      order
      le := le_rfl
      day := day.le }
  change S.clock.Spans _ _ (s.X (s.hub 0)) _
  rw [sl.color]
  exact swift

/-- Solver. Prices the aperture as high as needed (this will impose
corresponding lower bounds on widths, proportional to aperture).
The pre-rounded compactum for ingredients tagged to a salon is `s.zone`;
the compactum for contact-aperture fees (two slot palettes, clearance region) is `d.K`. -/
theorem event_after (D : Daylight S) (bound : Domain S.clock → ℝ)
    (sl : Polished s (g.y ()) p) (cg : Cusp g)
    (panels : Nonempty S.clock.Panel) (dim : ∀ k, 0 < S.clock.dim k)
    {w : S.clock.Panel → ℝ} (swift : S.clock.Spans p ((g.y ()).order false) s.z w)
    {n : Cradle l (g.y ())} (spun : n.nest.Spun) :
    ∃ d c, (⟨n, w, d, c⟩ : Event s g).Safe D ∧ bound d ≤ c.g := by
  obtain ⟨d, hd⟩ := event_daily D sl cg panels dim swift spun
  obtain ⟨r, hr, high⟩ := (hd.and (rat_high (bound d))).exists
  obtain ⟨C, ok⟩ := hr.exists
  exact ⟨_, _, ok, high.le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
