module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stencil
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker.Focal.FocalShift
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve

/-!
# Applying the comparison criterion for K

The joint test in terms of passive kernels on a cofinal selection of
gauges. Use with a booked reference at the user's appointment.

Here we only speak of efficacy at one geometry through the booking.
For legitimacy, also use with *the same booking serving as reference*
more widely. The raw representatives used as references in the test
then have actual standing more widely too (see `AssayLaw.prompt`).

-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris

open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

open Pair.Illum

/-- Bring any pearl across calendars having the same tray sequence,
keeping the very same sticker (may change auxiliaries). -/
theorem remount
    {I : Type} {U : UFrame I} {f g : Starlight}
    {F : Face} {m : f.records I} {n : g.records I}
    {p : (g.years I).Buttons} {s : ℕ → ℕ}
    (e : m.tray = n.tray) (h : Primed U p s F n) (x : Pearl f U m F) :
    ∃ y : Pearl g U n F, y.toSticker = x.toSticker := by
  have f : x.toSticker.Focal (n.station U F) :=
    x.valid.focal.byTray (.id U) (.of_forall (congrFun e))
  obtain ⟨_, _, v, w⟩ := h.pump f (zero_le_one' ℝ)
  have m : x.mark = n.mark F := x.marked.trans (congrArg (Roster.mark · F) e)
  refine ⟨⟨_, m, v, ?_⟩, rfl⟩
  rw [Hold.Wave, ← m]
  exact w

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {I : Type} {U : UFrame I}

open ArithmeticShtukas Choreo Stay

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
variable {P : Stay W} (J : Balcony P) (C : Coat P.seat J.seat)
  {a : S.QuakeShape} (t : Terrain P.l fun _ => a) (θ : Tune P.l a) (j : ℚ)
  (D : Daylight S) (d : Deck U) (m : entries P.seat I) (n : entries J.seat I)
  (r : (J.stay.role d (matchTo m n)).sheets)

/-- User (`P`) bringing an appointment; we also have access to a
reference booked at the same appointment. -/
structure Couple : Prop where
  scene : P.Scene t θ j D
  rank : (P.pulp t).RankDeck θ.pair.face d m
  seat : P.seat.sys.Attained
  ref_scene : J.stay.Scene t θ j D
  booking : J.stay.Booked t θ j U d (matchTo m n) r
  lit : C.Lit J

section Pair

variable (h : P.Spun θ U m)
  (x : Pearl P.playing U m θ.pair.fx)
  (y : Pearl P.playing U m θ.pair.fy)
  (Ω : Anchor.Plaque S)

/-- At one pair of width gauges, an authentic kernel, tested by
joint-level comparison with the reference on the raw contact mask. -/
def Sealed (b : Sb (skin x y)) : Prop :=
  let z := (gem h x y).toBuoy
  ∃ p, Impressed U _ _ _ (bookedValue J θ d m n r z Ω) p ∧
    Frost U C m n z (dent h x y b) p

def Pays : Prop :=
  ∃ b, Sealed J C θ d m n r h x y Ω b ∧ Pair.stepBank U _ b 0

/-- License at the gauge pair. Also records that we can apply reference
booking guarantees on that same sticker. -/
structure Testimony : Prop where
  cross : ∃ c, 0 < c ∧ Tender U J.seat (matchTo m n) (gem h x y).toBuoy θ.pair.face c
  license : License J C t θ j U m n (gem h x y).toBuoy 1 Ω
    (bookedValue J θ d m n r (gem h x y).toBuoy Ω)

variable {J C t θ j d m n r h x y Ω}

theorem Testimony.sealed_iff (e : Testimony J C t θ j d m n r h x y Ω) (b) :
    Sealed J C θ d m n r h x y Ω b ↔ P.Stencil t θ j U m h x y Ω b := by
  have ref := e.license.right zero_lt_one
  constructor
  · rintro ⟨p, q, f⟩
    exact (e.license.frost _ ((ref.exact_test p).mpr q)).mpr f
  · intro s
    obtain ⟨p, q⟩ := ref.achieves
    exact ⟨p, (ref.exact_test p).mp q, (e.license.frost _ q).mp s⟩

end Pair

/-- K criterion at one appointment. For each allowed mask, arbitrarily
wide choices of gauges with an authentic, rectangular kernel. -/
def Toll (h : P.Spun θ U m) (Z : Worth.Patch S) : Prop :=
  ∀ Ω, Z.Allows Ω →
    ∀ q, (θ.high j).Wide q →
      ∃ x y, Pays J C θ d m n r h x y Ω ∧ q < x.fare + y.fare

/-- Appointment warranty. Criterion and recovery of literal masks
at the indicated gauges. -/
structure Diagnosis : Prop where
  spun : P.Spun θ U m
  single (x : Pearl P.playing U m θ.pair.fx) (y : Pearl P.playing U m θ.pair.fy)
    (Ω) : (θ.high j).Wide (x.fare + y.fare) → Testimony J C t θ j d m n r spun x y Ω
  /-- Criterion, before any bond is secured. -/
  effective (Z) :
    Toll J C θ j d m n r spun Z ↔ P.Cofi t θ j U m Z
  /-- If a bond with punch is secured, all high gauge pairs pay;
  and the authenticated kernels are precisely the recipe's kernels. -/
  full {Z s} (bond : P.Bond t θ j U d m s Z)
    (punch : Punch (f := P.playing) θ.pair U m s (θ.high j).Wide)
    (x : Pearl P.playing U m θ.pair.fx) (y : Pearl P.playing U m θ.pair.fy)
    (high : (θ.high j).Wide (x.fare + y.fare)) {Ω} (a : Z.Allows Ω) :
    Pays J C θ d m n r spun x y Ω ∧
    ∀ b, Sealed J C θ d m n r spun x y Ω b ↔
      x.slate.crop y.slate (s.k (x.fare + y.fare) _ Ω) = b

structure VerdigrisLaw (W : Palace S) (D : Daylight S) : Prop where
  assay : AssayLaw W D
  diagnose {P : Stay W} {J : Balcony P} {C : Coat P.seat J.seat}
      {a : S.QuakeShape} {t : Terrain P.l fun _ => a} {θ : Tune P.l a} {j : ℚ}
      {I : Type} {U : UFrame I} {d : Deck U} {m n r} :
    Couple J C t θ j D d m n r → Diagnosis J C t θ j d m n r

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris
