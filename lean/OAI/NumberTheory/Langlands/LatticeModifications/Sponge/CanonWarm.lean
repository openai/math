module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Strike
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Awash
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Bulletin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Encore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Pay
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.PairWide
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Backdraft

/-! Canonical take at a fixed-palette episode. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply ArithmeticShtukas Choreo Iris Filter Cuisine Stamen

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} [Serre.Available.{0}]
variable {D : Daylight S} {a : S.QuakeShape} {d : Dealer S}
variable {x y : Qty} {z : Worth.Mask S} {q cost : ℝ}

open Quest Mandate in
private lemma Strike.coal
    {p : Nat.Primes} {l : S.Scope p}
    {t : Terrain l (fun _ => a)} {g : Tune l a}
    {I : Type} {M : Machine I} {r : Cab M (g.site t)} {C : CurtainFor r}
    (hit : Strike d t g x y z q cost)
    (b : KilnBeacon d r C 1 z)
    (snow : Snow (g.site t) 1 (x+y)) :
    Coalfire (station r) (recipe r C 1) z {g.pair.x} {g.pair.y} x y q cost := by
  have pos : 0 < Worth.mass z z := (worth_self z).symm ▸ hit.charge
  obtain ⟨_,_,_,_,call,δ,hδ,n,rfl,v,w,hv,le,rfl,rfl,k⟩ := hit.claim
  exact @b _ _ _ _ call _ le_rfl pos δ hδ n _ _ hv (by simpa using le) snow q
    (by rw [Rat.cast_one, one_pow, mul_one, worth_self]; exact k)

open Rush Lander Emission Anchor Stereo
open scoped Ac

variable {B : Backdrop} {G : Foundry B S} {s : G.Shop} [GenericKit.{0}]
  {J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p}

variable {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R o.p C} {H : Fleet R o.p}

variable {u : Hut s o l} {tape : Tape u.plate v} {sx : tape.Slot H}
variable {e : Episode l a V} {g : Tune l a}

theorem pg_canon [Loom] {r : e.AlbumRoll u}
    (air : e.OnAir D g)
    (steady : ∀ i, e.T i = e.t)
    (hit : Strike d e.t g x y z q cost)
    (h : Awash (stage V) (u.buttons e.width) (fun _ => S.clock.totalDim)
      g.pair (e.headliner u) r {g.pair.x} {g.pair.y} x y)
    (duet : e.Duet u g (g.high 1) r (e.book D sx g 1))
    (fire : ∀ i (b : e.Ground D g i), KilnBeacon d
      (b.persona sx).cab (b.persona sx).curtain 1 z) :
    PG ((e.headliner u).station (stage V) g.pair.face) r z
      {g.pair.x} {g.pair.y} x y q cost := by
  have wide := pair_wide (air.sky.sound_high zero_lt_one) hit.left hit.right
  apply pg_coalfire h hit.pos duet ⟨wide,Eventually.of_forall fun _ => wide⟩
  filter_upwards [air.ground] with i b
  rw [b.book]
  have strike : Strike d (e.T i) g x y z q cost := (steady i).symm ▸ hit
  have low := air.sky.covers zero_lt_one _ wide
  intro _ _ _ _ m p k l r
  exact strike.coal (fire i b) (b.outlook.snow b.pair zero_lt_one low) m p k l r

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
