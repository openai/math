module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height

/-!
# Two-place split shear

Here `l` denotes a pair of scopes at one split place setup, with
leg `i` having **different** evaluations on its factor. Boolean
`x = true` represents X (cheap); `x = false` Y (expensive).
The sign `o`, shape `a`, ordered color `t` are the same on both sides.

`Raw`: calibrate a two-row rational transvection on trajectory data,
with shear and temperature charge. The first row (`false`, cold)
is the base variant, the second (`true`, heated) the onset wiggle,
both on the main summand. Shear leak on X only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive
open Rates Filter FieldSetup Scope Real

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes}

structure Clash (l : Bool → S.Scope p) (a : S.QuakeShape) (o : Bool)
    (i : S.Leg) (t : S.clock.Color) : Prop where
  split (x : Bool) : (l x).theta = 1
  diff : (l true).τ.comp (a.step i).factor ≠ (l false).τ.comp (a.step i).factor
  ordered : Ordered p a o t

def bump (S : FieldSetup F) (i : S.Leg) : S.clock.Variant :=
  some (.inl (S.clock.onset (.inl i), true))

def mode (S : FieldSetup F) (i : S.Leg) (r : Bool) : S.clock.Variant :=
  if r then bump S i else none

def swipe : Matrix Bool Bool ℚ := Matrix.transvection true false 1

def temp (h : ℝ) (r : Bool) : ℝ :=
  if r then h else 0

variable {a : S.QuakeShape} {o : Bool}

def pattern (i : S.Leg) (t : S.clock.Color) (r : Bool) : S.Dial :=
  S.dial t (mode S i r)

/-- Each side has a thick envelope of (common to both row slots,
but particular to the plate) endpoint rungs at this charge depth. -/
structure Bar {l : S.Scope p} (X : l.Plate a o) (i : S.Leg) (t : S.clock.Color)
    (s D j : ℝ) (m : ℕ) : Prop where
  sane (r : Bool) : (X.path (pattern i t r) none j).Sane
  bounds (r : Bool) : Fr.Bounds (X.rung none (-m)) (X.rung none m)
    (X.path (pattern i t r) none j).M D
  thick_neg (r : Bool) : (X.period (pattern i t r) none (-m)).Thick (body s)
  thick_pos (r : Bool) : (X.period (pattern i t r) none m).Thick (body s)

/-- Sheet charge at depth D, on one row packet. -/
def SplitBill (s D γ : ℝ) (w : Sheet.Swatch Bool (S.Idx none))
    (x : Bool) (T : Bool → Traj p (S.Idx none)) : Prop :=
  ∃ pair : Bool → Sheet p (S.Idx none),
    (∀ r, (pair r).Valid s D (T r)) ∧
    Sheet.Ready pair s swipe w ∧
    ∀ h ∈ Set.Ioo 0 D, Sheet.bill pair swipe (temp h) =
      if x then -(γ * h) else 0

/-- Split bills can be calibrated with one swatch over **all**
sufficiently shallow plates. -/
def Tuned (l : Bool → S.Scope p) (a : S.QuakeShape) (o : Bool)
    (i : S.Leg) (t : S.clock.Color) (s γ k : ℝ)
    (w : Sheet.Swatch Bool (S.Idx none)) : Prop :=
  ∀ x (X : (l x).Plate a o), X.Realized →
    ∀ j ∈ Set.Ico 0 (1 : ℝ),
    ∀ D : ℝ, 0 < D → D ≤ k⁻¹ → X.Shallow (k*D) →
    ∀ m, Bar X i t s D j m →
      SplitBill s D γ w x (fun r => X.path (pattern i t r) none j)

def Raw : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : Bool → S.Scope p} {a : S.QuakeShape}
    {o i t},
    Clash l a o i t →
    ∃ γ > 0, ∃ k > 0, ∀ᶠ s in atTop, ∃ w, Tuned l a o i t s γ k w
