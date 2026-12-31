module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Fief
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch

/-!
# Fief activation ABI

Activates at a suitable actual campaign and unary horizontal pose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open Supply PIT Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}

def Site.fare {R : Province l} (s : Site R) (g : Face)
    (t : Terrain l y) (x : Qty) (b : ℚ) :=
  s.R (t.sched.paint g (fun i => (x i : ℝ))) b

/-- Legend unlocked at the epochs. -/
structure Holds (H : Legend.Patch l) (d : Deck U)
    (T : I → Terrain l y) (f : Face) (R : Province l) (j : ℕ) : Prop where
  honest : R.Honest
  can : ∀ᶠ i in U.f, ∃ t, Terrain.Fits f t ∧
    Terrain.Climate (d.epoch.inn i) f T t ∧ H.OpenAt (R.legend y j) t.venue

/-- Prices split at three sites in the same province. -/
structure Splice {R : Province l} (sa sb sc : Site R) : Prop where
  da : sa.D = sc.D
  db : sb.D = sc.D
  fee : sa.e ⊔ sb.e = sc.e
  pay : sa.R + sb.R = sc.R

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] {o : Outpost B}
  {l : S.Scope o.p} {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {P : Lander.Plate l E s}

/-- Generic horizontal comparison on tickets.
Use opals at yaw zero only with both inputs normalized at yaw zero. -/
def Ahead (d : Deck U) (T : I → Terrain l y) (g : Face)
    (ra rb : I → Ribbon o S) (x : Qty) (b c : ℚ) :=
  (b = 0 → ∀ i w, ra i 0 w = ⊥) ∧ (c = 0 → ∀ i w, rb i 0 w = ⊥) ∧
  ∀ {A m}, Tier d g 5 x A m →
    Tendsto (fun i => gap (ra i b (glyph d A i)) (rb i c (glyph d A i)) /
      (T i).unit B.gears (glyph d A i)) U.f (𝓝 0)

/-- Criterion for a given yaw treasury. -/
def Vested (D : Daylight S) (H : Legend.Patch l)
    (d : Deck U) (T : I → Terrain l y) (f g : Face)
    (a : ℚ) {R : Province l} (s : Site R) (r : I → Ribbon o S) :=
  0 < a ∧ ∃ j b, Holds H d T f R j ∧ a < b ∧ Fief D s d T g j b r 3

/-- Local activation promise. -/
structure Tranche (D : Daylight S) (H : Legend.Patch l)
    (d : Deck U) (T : I → Terrain l y) (t : Terrain l y) (f g : Face)
    (m : (s.theme I).Records) {e : I → ℝ}
    (τ : (I → Ribbon o S) → XP.Narrow (P.film.years e)) : Prop where
  brill {a R} {s : Site R} {r} : Vested D H d T f g a s r →
    XP.Brilliance (τ r) U g a m S.clock.totalDim (s.fare g t)
  quoin {ra rb x b c} : Ahead d T g ra rb x b c → XP.Quoin (τ rb) (τ ra) U g m x c b
  cloven {a R} {sa sb sc : Site R} {ra rb rc x b} :
    Vested D H d T f g a sa ra → Vested D H d T f g a sb rb →
    Vested D H d T f g a sc rc → Splice sa sb sc →
    XP.Live g a x b → Ahead d T g ra rc x b b → Ahead d T g rb rc x b b →
    XP.Cloven (τ ra) (τ rb) (τ rc) U g m x b

/-- Local hypotheses at an actual deck. -/
structure Held (P : Lander.Plate l E s) (d : Deck U)
    (T : I → Terrain l y) (t : Terrain l y) (f g : Face)
    (m : (s.theme I).Records) (e : I → ℝ) : Prop where
  wide : ∀ᶠ i in U.f, 1 ≤ e i
  fits : ∀ᶠ i in U.f, Terrain.Fits f (T i)
  final : Terrain.Fits f t
  climate : Terrain.Climate U f T t
  winter : Terrain.Season.In f T d.epoch
  under : d.Under f
  covers : d.Covers g
  ok : (P.film.patch T).OK d m
  sub : g ⊆ f
  unary : ∃ j, g.slots = {j}

end OAI.NumberTheory.Langlands.LatticeModifications.KH
