module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Vacancy
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Garnish
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Wages
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Ignition

/-!
# Staging ordinary Era assays.

Here:
* Context `Theatre`, exposure `Exposure`. Stationary terrain.
  Through any Legend earned at the actual exposure.
* Positive duty `Matures`, at yaw ≥0 and a positive-test width.
  Pins actual aperture vacancy on that positive test at every
  marker. In all slit widths. **Joint** compatible.
* Also `Script`, any Gallery unary toll approval
  (not tied to a particular receipt; here not even chosen).
  Its terms through actual payroll.
* Unary authentication `Spring`.

This is semantic Inspector duty for the Era **year**
window on ordinary markers (through an `Exposure`);
there are other authentication needs, e.g. on the
physical legitimacy of payroll and the gallery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument Filigree

variable {y : ℕ → S.QuakeShape}

/-- Context for ordinary era assays at a stationary venue, face and
slot. -/
structure Theatre (_ : m.Warranty s l H) (U : UFrame I) (y : ℕ → S.QuakeShape) where
  t : Terrain l y
  F' : Face
  f : Face
  j : ℕ
  d : Deck U
  r : ((m.script S).theme I).Records
  W : ℝ

namespace Theatre

open CategoryTheory.Langlands

variable (T : Theatre h U y)

abbrev venue : I → Terrain l y := fun _ => T.t
abbrev sta := T.r.station U T.f

abbrev SetUp : Prop := Held (o := m.outpost) h.plate
  T.d T.venue T.t T.F' T.f T.r (fun _ => T.W)

abbrev take (e : I → ℝ) (flap : I → Option Tray) : Lander.Shooting h.tape U y :=
  ⟨T.d,T.r,T.venue,T.W,e,flap⟩

structure Exposure where
  e : I → ℝ
  flap : I → Option Tray
  booked : (T.take e flap).Booked T.F'
  lit : (T.take e flap).run.Lit

/-- Through actual physical earning tickets years. -/
def Under (x : Qty) {d} (v w : Matter T.r d) : Prop :=
  ∀ A n, OrdMark T.sta x A n → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
    gap (v i (A i)) (w i (A i)) ≤
      ε * T.t.unit B.gears (wordAt (T.r i) (A i))

/-- Semantic duty at an ordinary positive.
Vacancy at aperture d comes e.g. from a series of Era pages (ordinary
depth displacement before wage reduction).
* The aperture plate means exactly this displacement.
* Thus so too the expanded claim in aperture W.
* Any other claim with this meaning pins the positive slit reading. -/
structure Matures (o : Ribbon m.outpost S) (z : ℚ) (x : Qty)
    {d : ℝ} (p : 0 < d) (le : d ≤ T.W)
    (v : ℕ+ → Matter T.r d) : Prop where
  ascending {j n} : j ≤ n → T.Under x (v j) (v n)
  horizontal : Approaches T.r U T.f x v (window T.r (fun _ => o) z)
  attests : Attests h T.r U T.f x v (plateAt h T.r d (fun _ => o) z)
  pin (k : Claim h T.r d) : Attests h T.r U T.f x v k →
    let p' := expand h T.r p le k
    let q := plateS h T.r T.W (T.W - d) (fun _ => o) z
    OrdLE T.sta x p' q ∧ OrdLE T.sta x q p'

variable {T} (e : T.Exposure)

abbrev Exposure.shot := T.take e.e e.flap
abbrev Exposure.vigil (P : Province l) : Vigil h.tape U y :=
  ⟨e.shot, H, T.f, _, _, P.legend y T.j, T.t, e.lit⟩

variable (T)

/-- Choice of approved gallery for a district. -/
structure Show (G : Legend.Patch l) {g : Rise l Unit} (a : District g) where
  P : Province l
  gal : Gallery P
  shows : a.Shows G gal

variable {G : Legend.Patch l} {g : Rise l Unit} {a : District g}

abbrev Show.fee (s : Show G a) (z : ℚ) (n : ℕ+) :=
  (z : ℝ) • s.gal.fee n

variable {T}

abbrev Exposure.showV (s : Show G a) := e.vigil s.P

/-- Chosen terms for Era geometry at yaw z.
Price bounded, and a ready copy of the year pages, for each depth. -/
structure Script (e : T.Exposure) (G : Legend.Patch l) (a : District g) (z : ℚ)
    extends Show G a where
  ceiling : ℕ+ → ℝ
  pages : ℕ+ → (e.vigil P).Copy
  bound (n) : (e.vigil P).Bounded (ceiling n) (toShow.fee z n)
  ready (n) : (e.vigil P).Ready (ceiling n) (toShow.fee z n) (pages n)

variable {e} {z : ℚ}
abbrev Script.vigil (s : Script e G a z) := e.vigil s.P

abbrev Script.vacancies (s : Script e G a z) (d : ℝ) :
    ℕ+ → Matter T.r d :=
  fun n => vacancy s.vigil d (s.pages n)

variable (T)

/-- Exposure credential. On actual appointments:
the ordinal Era marker weight thus cancels to physical length
per unit in both Approaches and Attests. -/
structure Seasoned (G : Legend.Patch l) : Prop where
  setup : T.SetUp
  exists_exposure : Nonempty T.Exposure
  payroll (e : T.Exposure) : ∃ dimmer, e.shot.Wages H G dimmer T.F'
  weather (e : T.Exposure) (i : I) : e.shot.Weather T.F' i T.t
  /-- The year badge is frozen for the entire epoch assay. -/
  frozen {x A n} : OrdMark T.sta x A n → T.d.epoch.Frozen A
  slots {x A n} : OrdMark T.sta x A n → ∀ᶠ i in U.f, (A i).pay.slots = T.f.slots
  badges {x A n} : OrdMark T.sta x A n →
    Tier T.d T.f 5 x A n ∧
    ∀ᶠ i in U.f, wordAt (T.r i) (A i) = glyph T.d A i ∧
      T.sta.unit n i =
        (B.fuel S).ribbon (glyph T.d A i) * T.t.unit B.gears (glyph T.d A i)

variable {T}

section

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
private lemma normalize {w u r d M ε : ℝ} (up : 0 < u) (rp : 0 < r) (dp : 0 < d)
    (eq : w = r * u) (le : M*r/d/w ≤ ε/d) :
    M ≤ ε * u := by
  subst w
  apply le_of_mul_le_mul_right _ rp
  calc
    M*r ≤ ε/d * (r*u) * d :=
      (div_le_iff₀ dp).mp ((div_le_iff₀ (mul_pos rp up)).mp le)
    _ = ε*u*r := by field_simp

variable {o : Ribbon m.outpost S} {x : Qty} {d : ℝ} {p₀ : 0 < d}
    {le : d ≤ T.W} {v : ℕ+ → Matter T.r d}

lemma Matures.physical (q : T.Matures o z x p₀ le v) (season : T.Seasoned G)
    {A n} (a : OrdMark T.sta x A n) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in U.f,
      rdist (v j i (A i)) (genRed _ (o z (wordAt (T.r i) (A i)))) ≤
        ε * T.t.unit B.gears (wordAt (T.r i) (A i)) := by
  have dp : (0 : ℝ) < Cloud.normalize d := (Cloud.normalize d).2
  filter_upwards [q.horizontal A n a _ (div_pos ep dp)] with j near
  filter_upwards [near, (season.badges a).2] with i h exact
  rw [← exact.1] at exact
  exact normalize (Terrain.unit_pos ..) ((B.fuel S).ribbon_pos _) dp exact.2 h

lemma Matures.under (q : T.Matures o z x p₀ le v) (season : T.Seasoned G) (j) :
    T.Under x (v j) (window T.r (fun _ => o) z) := by
  intro A n a ε ep
  obtain ⟨k,le,near⟩ := ((eventually_ge_atTop j).and
    (q.physical season a (half_pos ep))).exists
  filter_upwards [q.ascending le A n a _ (half_pos ep), near] with i g r
  have h : gap (v k i (A i)) (window T.r (fun _ => o) z i (A i)) ≤ _ :=
    (le_add_of_nonneg_right (gap_nonneg ..)).trans r
  refine (gap_triangle _ (v k i (A i)) _).trans ((add_le_add g h).trans ?_)
  exact le_of_eq (by ring)

end

/-- Exposure at gallery. Actual payroll through this gallery.
Era grammar `G` fixed. -/
structure Agrees (e : T.Exposure) (s : Show G a) : Prop where
  site : G.OpenAt (e.showV s).G T.t.venue
  palette : e.shot.Paletted G T.F' T.f (e.showV s).G T.t
  pay : (e.showV s).Authorized
  valid {z : ℚ} : 0 ≤ z → ∀ n, s.P.O.Valid (s.fee z n)
  bounds {z : ℚ} : 0 ≤ z → ∀ n, ∃ b, (e.showV s).Bounded b (s.fee z n)
  aligns {x A n d} : OrdMark T.sta x A n → d ∈ Set.Ioc 0 T.W →
    ∀ᶠ i in U.f, Aligns (e.showV s) d i (A i)

variable (T) [Serre.Available.{0}]

/-- Unary authenticity. A mature stationary gallery era. -/
structure Spring (G : Legend.Patch l) (a : District g)
    (rate : ℚ) (o : Ribbon m.outpost S) : Prop
    extends T.Seasoned G where
  pos : 0 < rate
  pin : Pinned g T.t T.j
  receipts : Garnish T.d T.t T.f T.j a rate o
  showpiece : Nonempty (Show G a)
  agrees (e : T.Exposure) (s : Show G a) : Agrees e s
  shown {q z : ℚ} {x} : q ∈ Set.Ioo 0 rate → XP.Live T.f q x z →
    Shown h U T.f T.r x (fun _ => o) z
  matures {q z : ℚ} {x} : q ∈ Set.Ioo 0 rate → XP.Live T.f q x z →
    ∀ {e : T.Exposure} (s : Script e G a z)
      {d} (p : 0 < d) (le : d ≤ T.W),
      T.Matures o z x p le (s.vacancies d)

variable {T} {rate : ℚ} {o : Ribbon m.outpost S}

omit [Serre.Available] in
lemma Agrees.terms {s : Show G a} (ok : Agrees e s) (hz : 0 ≤ z) :
    ∃ c : Script e G a z, c.toShow = s := by
  choose b bound using ok.bounds hz
  choose pages ready using fun n => ok.pay.exists_ready (bound n)
  exact ⟨⟨s,b,pages,bound,ready⟩,rfl⟩

lemma Spring.terms (sp : T.Spring G a rate o) (e : T.Exposure) (hz : 0 ≤ z) :
    Nonempty (Script e G a z) :=
  let ⟨s⟩ := sp.showpiece
  let ⟨c,_⟩ := (sp.agrees e s).terms hz
  ⟨c⟩

end Theatre

open Moray Wall
variable [Serre.Available.{0}]

structure Vernal (D : Daylight S) (G : Legend.Patch l)
    (h : m.Warranty s l H) : Prop where
  spring {I : Type} {U : UFrame I} {y} {T : Theatre h U y}
      {g : Rise l Unit} {a : District g} {K} {o : Ribbon m.outpost S} :
    T.SetUp →
    Campaign a D G T.d T.venue T.F' T.f T.j K →
    a.Paid T.d T.venue T.f T.j K (fun _ => o) →
    T.Spring G a (a.rate K) o

abbrev Theatre.Play (T : Theatre h U y) :=
  Moray.Watch h T.t T.f T.F' T.d T.r (fun _ => T.W)

/-- Pantry approval activates unary authenticity. -/
lemma Vernal.approve {D : Daylight S} {c : Census} {r : Reservoir}
    (v : Vernal D (c.emblem l) h)
    (fuel : Moray.Fuel D r c m.outpost l)
    {T : Theatre h U y} (watch : T.Play)
    {g : Rise l Unit} {P : Pantry g} {K} {f} {o : Ribbon m.outpost S}
    (clear : P.Clear D r K T.t T.f T.j f o) :
    T.Spring (c.emblem l) (P.district D f) (P.rate D K) o :=
  v.spring (watch.held clear.toCove)
    (clear.toGate.campaign fuel watch.toBerth f)
    (clear.paid watch.toBerth)

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
