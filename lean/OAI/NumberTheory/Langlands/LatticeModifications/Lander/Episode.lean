module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Shooting
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.ProvinceResults

/-!
# Shooting earnings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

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

namespace Shooting

open Custodian

variable (a : Shooting x U y)
  (H : Fleet R p) (Pch : Legend.Patch l)
  (dimmer : Finset ℕ → ℝ → ℝ)
  (f : Face)

/-- For airing without the nominal width being locked yet. -/
structure Slated : Prop where
  under : a.d.Under f
  checks : ∀ᶠ i in U.f, Agenda.Checks (P.film.patch a.T).agenda (a.year i)
    (fun j => (a.d.tray j).sigils) a.m.plan
  tray : ∀ᶠ i in U.f, (a.m i).tray = (a.back i).tray ∧ (a.m i).Sound
  back (i) : (a.back i).tray.Names ∧ a.d.tray i ⊆ (a.back i).tray
  winter : Terrain.Season.In f a.T a.epoch
  pos : 0 < a.W
  high (i) : a.W ≤ a.e i

structure Weather (i : I) (t : Terrain l y) : Prop where
  climate : Terrain.Climate (a.year i) f a.T t
  fits : Terrain.Fits f t

/-- Era earnings on the slot set. -/
structure Episode (i : I) (t : Terrain l y) : Prop extends a.Weather f i t where
  ci : (a.year i).CI
  morning : Spark.Morning a.series (a.year i) H f a.T t (a.mask i)
  equipped (j) : Spark.Equipped (holders a.h j)
  results : Spark.Results a.series (a.year i) a.T t (H.ore S) (a.mask i) Pch True dimmer
  behind {A B} : A ⊆ a.mask i → B ⊆ a.mask i →
    lags (a.d.tray i) A B →
    Terrain.Behind (a.year i) a.z A B
  rated {A} : A ⊆ a.mask i →
    ∀ᶠ j in (a.year i).f,
      ((a.series j).stall (a.T j) (H.ore S) A (fun _ => ())).unit = (a.rates H j).unit A
  trusted {Z σ} (G : Legend l y Z σ) : Pch.OpenAt G t.venue →
    ((a.booklet H G).wallet (a.year i)).Trusted G.O (holders a.h) (dimmer Z)
      (G.width t) (Spark.Listed (a.mask i) Z) (lags (a.d.tray i))

variable {σ : Type} {Z : Finset ℕ}

/-- Activated painting for a legend in a narrower palette:
the chosen weather can vary between episodes, but its painting remains
rigid on this palette. -/
structure Paletted (g : Face) (G : Legend l y Z σ) (t : Terrain l y) : Prop where
  nonempty : g.Nonempty
  sub : g ⊆ f
  slots : Z = g.slots
  rigid : ∀ᶠ i in U.f, ∃ v, a.Weather f i v ∧ Pch.OpenAt G v.venue ∧
    G.paint v g = G.paint t g

def Imprints.{u} : Prop :=
  ∀ {g : Face} {M : Type u} {b : Booklet a.h a.b M}, g.Nonempty → g ⊆ f →
    a.Stores H g.slots b → b.Imprint (a.station g) a.d (a.rates H) a.W

structure Earnings : Prop where
  ground : a.run.Ground
  episodes : ∀ᶠ i in U.f, ∀ t, a.Weather f i t → a.Episode H Pch dimmer f i t

structure Wages : Prop extends a.Earnings H Pch dimmer f where
  deep : a.h.Deep U
  printing (g) : Printing (a.station g) a.d (a.rates H) a.b
  imprint₀ : a.Imprints.{0} H f
  imprint₁ : a.Imprints.{1} H f
  good {g Z σ} {G : Legend l y Z σ} {t} {lit} :
    a.Paletted Pch f g G t → (a.period H g G t lit).Good

end Shooting

namespace Tape

/-- Licenses for payments. -/
structure Licenses (x : Tape P D) (H : Fleet R p) (Pch : Legend.Patch l)
    (dimmer : Finset ℕ → ℝ → ℝ) : Prop where
  earns {I : Type} {U : UFrame I} {y} {a : Shooting x U y} {f} :
    a.Slated f → a.Earnings H Pch dimmer f
  wages {I : Type} {U : UFrame I} {y} {a : Shooting x U y} {f} :
    a.Booked f → a.Wages H Pch dimmer f

end Tape
end Lander

end OAI.NumberTheory.Langlands.LatticeModifications
