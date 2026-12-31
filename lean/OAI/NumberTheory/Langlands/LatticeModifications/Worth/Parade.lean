module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.ProvinceResults
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceMorning
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceHarp
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-!
# Annual reserve of actual sparks

Interface to joint peak economics. One fixed terrain in all years,
arbitrary badge readings there. With a frame with deck, its inner
(year) epoch indexes a regime of wages for a frozen mask of badges.
Each applicable epoch also supports pitches (plugged Harps).

The gears are eventually arbitrarily wide (outer-year, inner epoch),
not necessarily arbitrarily wide inside an epoch.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open CategoryTheory.Langlands

open Filter Supply Custodian PIT
variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {q : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope q} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}

/-- Reserve; we use even a fixed Vocalist for all years. -/
structure Parade (H : Fleet R q) (t : Terrain l y) (b : Books h.gears) where
  f : Face
  C : Ac.{0}
  [abel : Abel C]
  [tau : TauDepth C]
  [meas : Measured C]
  [complete : LengthComplete C]
  [core : LocalCore C]
  [sem : SemTensor C]
  [tail : TailTensor C]
  [star : StarTensor C]
  [window : WindowTensor C]
  v : Vocalist R q C
  z : I → Badge → ℕ
  light i : Spark S v.vox (z i) (h.gears i) (b i)

namespace Parade

attribute [instance] abel tau meas complete core sem tail star window

variable {H : Fleet R q} {t : Terrain l y} (P : Parade H t b) (D : Deck U)

structure Day (i : I) : Prop where
  member : H.Member P.v
  fits : Terrain.Fits P.f t
  ci : (D.epoch.inn i).CI
  morning : Spark.Morning P.light (D.epoch.inn i) H P.f (fun _ => t) t (D.tray i).badges
  equipped : ∀ᶠ j in (D.epoch.inn i).f, Spark.Equipped (holders h j)
  behind {a b} : a ⊆ (D.tray i).badges → b ⊆ (D.tray i).badges →
    lags (D.tray i) a b → Terrain.Behind (D.epoch.inn i) P.z a b
  lane (j a b) : a.lane = b.lane → P.z j a = P.z j b
  plugged : Spark.Plugged (fun _ => P.v) P.light (D.epoch.inn i) (D.tray i).badges

structure Ready : Prop where
  days : ∀ᶠ i in U.f, P.Day D i
  deep (x : ℝ) : ∀ᶠ i in U.f, ∀ᶠ j in (D.epoch.inn i).f, x ≤ (h.gears j).c.W

end Parade

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
