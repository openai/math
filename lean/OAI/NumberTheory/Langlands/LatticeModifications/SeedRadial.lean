module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Available
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.Mills
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.CategoryTheory.Langlands.Reduction

/-!
# Billing one worker by linear forms

Output interface (P4 `rates:coordinate`, worker part).
Pin offers on a bounded set of recuts suffice to add a small linear charge
throughout the inner depth range, with delivery at exact depths.

As for pin offers, the depths here are absolute and not gauge-normalized.
Keep a gap, chosen proportional to the gauge `u`.
Reading side is fixed; slopes are supported on coordinates owned by this side.
Arch labels can be fixed (for appending worker-only chips) or extremely close
(for the small-order box lower bound).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Rates Real

namespace Pin

section
variable {Leg : Type} [Fintype Leg] (c : ClockData Leg)

/-- Allow this much relative width of the pin band in radial pricing. -/
def spread (B g width : ℝ) := min width (g / (16 * (B + g)))

lemma spread_pos {B g width : ℝ} (hB : 0 < B) (hg : 0 < g) (hw : 0 < width) :
    0 < spread B g width := by unfold spread; positivity

/-- Fraction of chip width per variant at the limit. -/
def share (k : ℕ) : ℝ := (2 ^ (k+2))⁻¹ / Fintype.card c.Variant

lemma share_pos (k : ℕ) : 0 < share c k := by
  have : 0 < Fintype.card c.Variant := Fintype.card_pos
  unfold share
  positivity

/-- Boundedness condition on onset clocks. -/
def Ticking (B : ℝ) (t : c.Color) : Prop :=
  ∀ i, clock c t i ∈ Set.Icc B⁻¹ B

/--
Common radial pricing capacity on **each** axis.
* `B` bounds clocks, inverse clocks, and depths (in gauge units).
* `g` is the minimum pin depth gap (in gauge units).
* `width` is the available pin (relative) band width.
* `k` is the worker index (zero-based).

We allocate a positive fraction of recuts to each axis.
-/
def capacity (B g width : ℝ) (x : Chip) (k : ℕ) : ℝ :=
  x.width * share c k * exp (-(Fintype.card c.Osc + 4 : ℝ)) * B⁻¹ * spread B g width

lemma capacity_pos {B g width : ℝ} (hB : 0 < B) (hg : 0 < g) (hw : 0 < width)
    (x : Chip) (k : ℕ) :
    0 < capacity c B g width x k := by
  have := share_pos c k
  have := spread_pos hB hg hw
  unfold capacity
  positivity

end

/-- Worker price slack. -/
def fuzz (m : Micro) (u : ℝ) := u * m.M ^ (-0.05 : ℝ)

end Pin

open Pin
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}

namespace Pin

variable {l : S.Scope p} {q : l.Quake} {w : S.Reading}

/-- Jitter allowed. -/
def Close (S : FieldSetup F) (m : Micro) (x y : MGL.AutoSpace S.n F) : Prop :=
  y = x ∨ ∃ g : Offset S.n F, y = (Offset.adel g)⁻¹ • x ∧
    ∀ b, ‖(S.move b g).val - 1‖ ≤ m.ordinaryBlur / (m.bandwidth * m.M^500)

/-- Fee claim at one position; price interval displayed as lower, upper.
Upper may be disabled. Very low prices are free. -/
def Rung (X : q.Loupe w) (z : S.clock.Osc → ℝ) (gap : ℝ)
    (slope : S.clock.Osc → ℝ) (m : Micro) (u H : ℝ) (y : q.Pair) (lo hi : ℝ) : Prop :=
  (lo ≤ 0 ∧ H ≤ hi) ∨
  (Close S m X.center.label y.label ∧ ∃ d ∈ seats z gap, Pitched p d ∧ y ∈ X.shell d ∧
    lo ≤ slope ⬝ᵥ d - fuzz m u ∧
    (H ≤ hi ∨ (Target X y d ∧ slope ⬝ᵥ d + fuzz m u ≤ hi)))

end Pin

namespace Vox

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable (D : Vox R p C)

/-- Standard requirements on samples here. -/
def ClearSong {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    (x : Chip) {m : Micro} {j : m.Leaf} (song : h.Songs p m j) : Prop :=
  (D.vibe song).Taut x ∧
    ∀ r, (song r).Sane ∧ (song r).Bounded m.coarse

variable [SemTensor C]

/-- Billing guarantee, expected eventually for fixed S, x, B g width positive. -/
structure Radial (D : Vox R p C) (S : FieldSetup F)
    (x : Chip) (m : Micro) (B g width : ℝ) : Prop where
  pays {l : S.Scope p} {q : l.Quake} {w : S.Reading}
      {s : Bool} {t : S.clock.Color} (ht : Ticking S.clock B t)
      {X : q.Loupe w} {u : ℝ} (hu : 0 < u)
      {z : S.clock.Osc → ℝ} (hz : ∀ i, z i ∈ Set.Icc 0 (u*B))
      (ha : Available X s t m u z (u*g) width)
      {H : ℝ} (hH : 0 < H) (hw : H ≤ u * m.M ^ (0.05 : ℝ))
      (k : Fin m.trunc)
      {slope : S.clock.Osc → ℝ} (hs : ∀ i, slope i ∈ Set.Icc 0 (capacity S.clock B g width x k))
      (ho : ∀ i, slope i ≠ 0 → w i.1 = s)
      {ι : Type} [Fintype ι] (y : ι → q.Pair) {lo hi : ι → ℝ}
      (hc : ∀ i, D.ClearSong x (((y i).site s).songs t m (some (k,false))))
      (hr : ∀ i, Rung X z (u*g) slope m u H (y i) (lo i) (hi i)) :
    Pays H (fun i => genRed H (D.leaf x (((y i).site s).songs t m (some (k,false))) 0))
      (m.leafTail 0) lo hi (m.leafTail 0 * u * exp (-(m.M ^ (0.2 : ℝ))))

end Vox

end OAI.NumberTheory.Langlands.LatticeModifications
