module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Splitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Stairs
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Brunch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf

/-!
# Pulp bookings for Primetime

Candle data and serial data are specified independently of stage
temperature rows and frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Emission Couture Solo Filter
open PIT Cuisine

section Pulp
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {P : Pulp W}

variable {Z : Type} {t : Stereo.Twin} {z : Zoom t Z}
variable [VelocityKit.{0}] {pol : P.act.Polished}

/-- The pair of stationary coupons to test. -/
abbrev Coupons (P : Pulp W) := Bool → P.seat.Opals

variable (pol)

abbrev beams (o : Coupons P) : Spotlight (P.film pol) :=
  fun a w => (P.candle pol (P.gift (o a)) w).cut

/-- Frame transformation for a Pulp Era Gala:
the broadcast uses outer frame `V.bind J`.
 Terrain constant.
-/
abbrev reel {I : Type} (V : UFrame I) (w : I → ℝ) (J : I → UFrame ℕ) :
    Serial (P.film pol) P.y :=
  ⟨I, V, fun _ => P.t, w, P.face, J⟩

structure Billable (o : Coupons P) (z : Zoom t Z) : Prop where
  sound : z.σ.Sound
  aperture (a) : 0 < z.aperture a
  subset : t.face ⊆ P.face
  stairs (a) : ∃ b rate,
    z.aperture a ≤ b ∧ P.Stairs pol (subface t a) (o a) b rate

variable {I : Type} {U : UFrame I}

/-- Claims a Stairs coupon grants XP Brightness in a single qualifying
deck. -/
theorem Billable.bright {o} (h : Billable pol o z)
    (a : Bool) {d : Deck U} {m w} (deck : P.ActDeck (subface t a) d m w) :
    Bright (m.station U (subface t a)) (z.aperture a)
      ((beams pol o).booth w m a) := by
  obtain ⟨b, rate, le, stairs⟩ := h.stairs a
  have lit := (stairs.brilliance deck).lit
  exact dim (Primetime.bright deck.ne lit.pos lit.pledge.rates lit.stretch) deck.ne (h.aperture a) le

variable [Serre.Available.{0}]

/-- Bare facilities of a joint occurrence. -/
structure Soundstage (t : Stereo.Twin) {M : Machine I}
    (s : PIT.Station I) (v : Viewer M) : Prop where
  joint : Studio s v
  solo : M.SoloSlot s.U
  side (a : Bool) : Studio (axis t s a) v

variable {pol}

/-- An actual gathering hosts all unary and joint sub-meetings. -/
def Hosts (P : Pulp W) (d : Deck U) (m) (w) :=
  ∀ g : Face, g ⊆ P.face → g.Nonempty → P.ActDeck g d m w

omit [Serre.Available] in
theorem Billable.hosts {o} (h : Billable pol o z)
    {d : Deck U} {m w} (host : Hosts P d m w)
    (a : Bool) : P.ActDeck (subface t a) d m w :=
  host _ (fun _ i => h.subset ((bay_avenue h.sound a).subset i))
    ⟨_, (bay_avenue h.sound a).run.mem⟩

theorem Billable.casts {o} (h : Billable pol o z)
    {d : Deck U} {m w} (hosts : Hosts P d m w)
    (venue : Soundstage t (m.station U t.face) (((P.film pol).years w).viewer m)) :
    Casts (m.station U t.face) (((P.film pol).years w).viewer m)
      ((beams pol o).booth w m) z where
  joint := venue.joint
  solo := venue.solo
  studio := venue.side
  bright a := Billable.bright pol h a (h.hosts hosts a)

open Rush
variable [Reamp.{0}]
variable {V : UFrame I} {w : I → ℝ}

/-- The actual finale hosts all subfaces. -/
theorem hosts_finale [V.CI] (duty : P.Duty pol)
    (warm : ∀ᶠ i in V.f, 1 ≤ w i) :
    let j := (P.film pol).finalPad V P.face (P.pose I)
    Hosts P {j.card} j.data (w ∘ Sigma.fst) := by
  have live :
      (P.film pol).Active (γ := (⊤ : TempoBand (stage V))) (P.plate pol).dials P.degree
        P.face (P.pose I) w :=
    duty.warm.active ‹V.CI› duty.nonempty duty.tempo
      (finalTempo_valid duty.tempo) (goodStage (duty.fits.const V)) warm
  intro j g sub ne
  have fit := live.pad sub
  exact ⟨Pulp.onDeck fit ne, fit.works, by
    apply (UFrame.eventually_bind ..).mpr
    exact warm.mono fun _ h => .of_forall (fun _ => h)⟩

variable [OpenWater] {J : I → UFrame ℕ}

/-- Recover unary paid Peer over each rerun measurement.

The mini-finale and the matinee over a single setting use definitionally
the same unary stations, equipment and torches. Thus Actual Age and Stairs
again apply; only require temperature ≥ 1 for this step.
This matters because relay through reruns requires registering a fixed
(ground) recipe's Preview while allowing the unary paid challengers to be
issued *after* rerun indices have been introduced. -/
theorem Billable.matinee {o} (h : Billable pol o z)
    (duty : P.Duty pol) (i : I) [(J i).CI] (warm : 1 ≤ w i) :
    (reel pol V w J).Matinee z (beams pol o) i := by
  let short := hosts_finale (V := J i) (w := fun _ => w i)
    duty (.of_forall fun _ => warm)
  intro a
  have deck := h.hosts short a
  have peer := (Billable.bright pol h a deck).peer rfl (deck.age duty.toFits duty.warm).aboard
  exact peer

variable [GeneralizedBooleanAlgebra Z]

theorem Billable.shows [V.CI] [∀ i, (J i).CI] {o} (bill : Billable pol o z)
    {k : Reruns (reel pol V w J).calendar Z}
    (h : ∀ᶠ i in V.f, Sleeve.Preview ((reel pol V w J).previewPlan z (beams pol o) i (k i)) (J i))
    (venue : Soundstage t ((reel pol V w J).station t.face) (reel pol V w J).v)
    (duty : P.Duty pol)
    (warm : Tendsto w V.f atTop) {r}
    {fee}
    (server : (reel pol V w J).Server t.face z.σ.Wide r k fee) :
    (reel pol V w J).Shows z (beams pol o) r k := by
  have ok := warm.eventually (eventually_ge_atTop 1)
  have eve : (reel pol V w J).Evening z (beams pol o) :=
    bill.casts (hosts_finale (V := V.bind J) duty
      (by
        apply (UFrame.eventually_bind ..).mpr
        exact ok.mono fun _ hi => .of_forall (fun _ => hi))) venue
  obtain ⟨_, cal, _⟩ := eve.joint.salad
  exact {
    strait := bill.sound
    aperture := bill.aperture
    shared := server.split.shared cal
    evening := eve
    matinee := ok.mono fun i hi => bill.matinee duty i hi
    preview := h
  }

end Pulp

open scoped Ac

variable [Serre.Available.{0}] [OpenWater] [HarborCore] [Bare.Hand]
variable {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} {x : Years K T}
  {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {m : T.Records}

theorem studio {F : Face} (h : Tide.Primed U p s F m) :
    Studio (m.station U F) (x.viewer m) := by
  obtain ⟨_,age⟩ := h.age
  have f := (Bare.Hand.ready (v := x.viewer m) age.dock).fluent
  obtain ⟨vol, cal, _⟩ := h.calories
  refine ⟨f.aboard, ⟨_,cal,era_salad h cal⟩, f.heading, f.regular.toRates, ?_⟩
  intro y b zone
  exact (f.regular.stretch y b zone y zone le_rfl).2

theorem soundstage {t : Stereo.Twin} (h : Tide.Ready U p s t m) :
    Soundstage t (m.station U t.face) (x.viewer m) where
  joint := studio h.xy
  solo := h.soloSlot
  side
    | false => studio h.l
    | true => studio h.r

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
