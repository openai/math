module

public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Mouth
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Circle
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.CircleX
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Episode data and contact forecast

Base language for anchor recovery statements. Uses arbitrary stations.
An episode fixes also
a decomposition of the word into two words. Its `fore` is the
contact forecast per unit area before multiplying by `sigma`.

`Roof` is the through-range upper pressure bound in this setting.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Anchor
open Filter
variable {a : S.QuakeShape}

/-- Geometric conditions on banner. -/
structure Banner.Law (b : Banner l a) (K : Set S.clock.Color) (R : ℝ) : Prop where
  ne : b.x ≠ b.z
  ordinary : a.Ordinary
  compact : Daylight.Compact p a K
  pos : 0 < R
  native : b.Native
  lower : ∀ i, R ≤ b.w i
  price : 0 < b.j

/-- Station year with the two slots over shape a. -/
structure Episode (I : Type) (l : S.Scope p) (a : S.QuakeShape) where
  U : UFrame I
  X : Badges
  Y : Badges
  A : Badges
  r : Station I l (fun _ => a)

namespace Episode

variable (e : Episode I l a)

def total : ℝ := ∑ d ∈ e.A, (e.r.x d).width

def polar : S.clock.Jump → ℝ :=
  fun j => ∑ d ∈ e.A, (e.r.x d).width * S.clock.len (e.r.s0.color d.col) j

def fore (b : Banner l a) (j : ℝ) : ℝ :=
  S.clock.contact b.w (S.clock.signed (S.clock.span e.polar)) j

abbrev sigma := e.r.s0.sigma e.A

lemma sigma_pos : 0 < e.sigma := Schedule.sigma_pos ..

structure Valid (b : Banner l a) (K : Set S.clock.Color) : Prop where
  ci : e.U.CI
  valid : e.r.Valid e.U e.A
  season (s) (h : s ∈ e.A.slots) : (e.r.v0.quake s).InSeason
  partition : Partition b.x b.z e.X e.Y e.A
  color : ∀ d ∈ e.A, e.r.s0.color d.col ∈ K
  same : ∀ᶠ i in e.U.f, b.Same (e.r.v i)

structure Thru (b : Banner l a) (K : Set S.clock.Color) (R : ℝ) (D : Daylight S) : Prop where
  left : b.j ≤ D.apertureX b.root K R e.r.x e.X
  right : b.j ≤ D.apertureX b.root K R e.r.x e.Y

variable {b : Banner l a}

/-- Printed expectation before subtracting displacement. -/
def expect (b : Banner l a) (Ω : Plaque S) (j t : ℝ) : ℝ :=
  e.sigma * area Ω * t * ∫ x in (0:ℝ)..j, e.fore b x


variable [GenericKit.{0}] [Serre.Available.{0}]
  {L : LabelKit} {A : RateAtlas L}

variable (b) (g : Stage A p I) (h : g.Valid e.r e.U e.A)

/-- Length of contact displacement. -/
def paid (v : Viewport e.U) (Ω : Plaque S) (j t : ℝ) : ℝ :=
  rk ((g.cap e.r e.A).reel h v (e.r.Home e.U e.A) b.x b.z b.w t Ω (j * t))

structure Cap : Prop where
  mono : MonotoneOn (e.fore b) (Set.Icc 0 b.j)
  bound (v : Viewport e.U) (_ : ∀ i, v.width i = 1)
    {j t : ℝ} (_ : j ∈ Set.Ioo 0 b.j) (_ : 0 < t)
    (Ω : Plaque S)
    (_ : (g.cap e.r e.A).HasReel h v (e.r.Home e.U e.A) b.x b.z b.w t Ω (j * t)) :
    e.paid b g h v Ω j t ≤ e.expect b Ω j t

end Episode

variable [GenericKit.{0}] [Serre.Available.{0}]
  {L : LabelKit} {A : RateAtlas L}

/-- Joint upper bound on contact displacement in aperture interior. -/
def Roof (f : Fleet A p) (l : S.Scope p) (D : Daylight S) : Prop :=
  ∀ {a} {b : Banner l a} {K R}, b.Law K R →
  ∀ {I} (e : Episode I l a), e.Valid b K → e.Thru b K R D →
  ∀ (T : f.Round I) (h : T.Valid e.r e.U e.A),
  e.Cap b (T.stage S) h

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
