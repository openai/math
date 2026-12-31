module

public import OAI.NumberTheory.Langlands.ULPlan.Complete
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Radar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
public import OAI.NumberTheory.Langlands.LatticeModifications.Upgrade

/-!
# The boiler room

Era ticket kernels in the high-width cone. One keeps actualEra
costs for a rational invoice simultaneously on the film and meal
sides. This will be used twice:

* first, at any running era width, for sticker-stability of spend;
* second, after the trident, for the actual recipe given by
  subdividing orders on any plaque.

All kernel recipes and transport assertions are passage-wise:
there is no arbitrary choice of a representative batch to define the
recipe.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}



omit [GenericKit] [VelocityKit] in
lemma meal_complete [U.CI] {M : Machine I} (p : Lamps M) :
    LengthComplete (bowl U p).C :=
  inferInstanceAs (LengthComplete (plank U p).cat)

attribute [local instance] meal_complete

abbrev Dial.Big {p : Nat.Primes} {l : S.Scope p} (g : Dial l a) (q : Qty) :=
  g.pair.face.White q ∧ g.High q

abbrev Rig.auto (R : Rig s o l) (x : Slab o l a U) (g : Dial l a) (W : I → ℝ) :=
  (R.career x g W).lot.M

abbrev Rig.fire (R : Rig s o l) (x : Slab o l a U) (g : Dial l a) (W : I → ℝ) :=
  (R.career x g W).lot.v.lamp

abbrev Freight {M : Machine I} (s : PIT.Station I) (p : Lamps M) (t : Twin) (q : Qty) :=
  Current s p False (Tandem s p {t.x} {t.y} q)

/-- Ability to haul, on the XY face, at positive payment scale. -/
def Hauls {M : Machine I} (s : PIT.Station I) (p : Lamps M) (t : Twin) :=
  ∀ {q b m n b' m' n' c}, Swell M s q b m n c → Swell M s q b' m' n' c →
    0 < c → ∃ i, Freight s p t q b b' i

abbrev FareRat (q : Anchor.Fare) :=
  ∃ u : ℚ × ℚ, q = ((u.1 : ℝ),(u.2 : ℝ))

/-- Era-level hall test. -/
def Stairs (D : Daylight S) (R : Rig s o l) (g : Dial l a) :=
  ∀ {I : Type} {U : UFrame I} {x : Slab o l a U},
    x.Licensed D R.ask g → ∀ {k k'}, x.Orders g k → x.Orders g k' → k.fare = k'.fare →
      ∀ {W : I → ℝ}, Running U W →
        Crest.Level FareRat U (x.book o g k) (x.book o g k') W

/-- Required from Crest (static investment plus upstairs upgrade). -/
def Upgrade (D : Daylight S) (R : Rig s o l) (g : Dial l a) :=
  Stairs D R g →
    ∀ {I : Type} {U : UFrame I} {x : Slab o l a U},
      x.Licensed D R.ask g → ∀ {k}, x.Orders g k →
        Crest.Paid FareRat U (x.book o g k) (g.price x.t k.fare)

structure Boilers (R : Rig s o l) (x : Slab o l a U) (g : Dial l a) (W : I → ℝ) where
  wrap : Recipe U (R.fire x g W) (g.b.Invoice (venues x.T))

local notation "K" => R.career x g W
local notation "M" => R.auto x g W
local notation "p" => R.fire x g W
local notation "tkt" => g.b.Invoice (venues x.T)

variable {w : Boilers R x g W}

namespace Boilers

variable (w : Boilers R x g W)

def recipe [U.CI] : Recipe U p (Plaque S) :=
  ⟨fun q b => sweep U (w.wrap.k q b)⟩

abbrev draft [U.CI] : (K).Draft :=
  ⟨fun t => w.recipe.k t.fare (t.batch (K).lot)⟩

structure Steam (ok : tkt → Prop) : Prop where
  sends {q b y m c q' b' y' m' c'} :
    g.High q → Swell M (K).st q b y m c →
    g.High q' → Swell M (K).st q' b' y' m' c' →
    q ≤ q' → (∀ᶠ i in U.f, y i ≤ y' i) →
    ∀ (f : Tape M b b') (d : tkt), ok d →
      (mealMap U p f).push (w.wrap.k q b d) ≤ w.wrap.k q' b' d
  dispatch {q b y m c b' y' m' c' i} :
    g.High q → Swell M (K).st q b y m c → Swell M (K).st q b' y' m' c' →
    Freight (K).st p g.pair q b b' i → ∀ (d : tkt), ok d →
      i.hom.push (w.wrap.k q b d) = w.wrap.k q b' d
  radar {t : Buoy I B.N.op} {c} :
    g.High t.fare → t.Valid (K).lot → Billable K t c →
      Radar (U := U) (z := (K).radio t) (x.book o g t.toSticker) ((K).footage (R.movies x g W) t) c
        (w.wrap.k t.fare (t.batch (K).lot)) ok

end Boilers

structure BoilerRoom (R : Rig s o l) (x : Slab o l a U) (g : Dial l a)
    (W : I → ℝ) : Prop where
  hot : ∃ v : Boilers R x g W, v.Steam (fun d => d.Valid U)
  freight : Hauls (R.career x g W).st (R.fire x g W) g.pair

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
