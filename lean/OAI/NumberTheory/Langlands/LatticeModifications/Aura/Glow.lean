module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery

/-!
# Earnings at the positive sticker for the arithmetic kernel

At a stationary appointment, independent of any mask assumption,
we can ask for the `Aura` phenomenon: authenticity of the coupons
(whose recession join is the arithmetic mask sought in
`Solo.Stay.Accrues`). See `Glow`.

We ask for this precisely for the contribution **at** the sigil words
of the sticker, with the years indexed by years × Unit as in
`Solo.Stay.Stamp.Earned`. The epoch is the **same one**, i.e., the one
of this very deck, with Unit attached. Likewise the route claims the
same zoom and records. This yields e.g. lease settlement (for both point
slots) at this epoch. See `Halo`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aura
open ArithmeticIntersections Arith Supply Stereo Almanac Solo Stay Stamp Cuisine.Tide ArithmeticShtukas Choreo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable (P : Stay W) {a : S.QuakeShape} (t : Terrain P.l fun _ => a)
  (θ : Tune P.l a) (j : ℚ)
  {I : Type} {U : UFrame I} (d : Deck U)
  (m : (P.seat.script.theme I).Records)
  (z : Buoy I W.bg.N.op)

abbrev month : (timing U).Epoch := d.epoch.left _

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] in
lemma month_inn (i : Log I) : (month d).inn i = timing (d.epoch.inn i.1) := rfl

abbrev route (i : Log I) : Route (Log I) :=
  ⟨((z.onSlots {θ.pair.x}).bag i.1).pay, ((z.onSlots {θ.pair.y}).bag i.1).pay,
    (z.bag i.1).pay, fun k => (d.tray k.1).badgeZoom⟩

variable [VelocityKit.{0}] [Serre.Available.{0}]

abbrev Lit (R : Set (P.l.RootDay a)) :=
  Halo (actual P t θ j m z) (month d) (route P θ d z) t ((θ.dial j).price t z.fare) θ.n R

variable (W)

/-- Coupon authenticity at all nodes, at any admissible sticker. -/
def Glow (D : Daylight S) : Prop :=
  ∀ {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a} {θ j},
    P.Scene t θ j D →
    ∀ {I : Type} {U : UFrame I} {d : Deck U} {m},
    (P.pulp t).RankDeck θ.pair.face d m →
    ∀ {z : Buoy I W.bg.N.op}, z.Focal (m.station U θ.pair.face) →
    (θ.dial j).High z.fare →
    Lit P t θ j d m z Set.univ

end OAI.NumberTheory.Langlands.LatticeModifications.Aura
