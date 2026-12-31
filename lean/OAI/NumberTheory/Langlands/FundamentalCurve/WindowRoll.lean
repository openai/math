module

public import OAI.NumberTheory.Langlands.WireSys.Sub
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Rolling out to wider tape, focusing, and charging the comparison

`Roll` abstracts one choice of width, focus slot, and comparisons at
points. A roll projects to the narrow tape by an arrow from narrow into
wide. `Flow` is a whole family of rolls plus scale and base fees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory Filter
open scoped Ac

variable {C : Ac} [Tensor C] {Ω : Type*}

/-- Data of a rollout. In a good rollout we have a `tax` function charging
for comparison of a wide-tape predicate (in the clear subsystem) with a
predicate of the target. It behaves like a gap in a common target. -/
structure Roll (S : WireSys C) (T : C) (q : Ω → RankPP C) where
  W : C
  ρ : Mor T W
  H : S.Sub
  tax (z : Ω) {X} : S.pred (X ⊗ₒ W) → (q z).pred X → ℝ

variable {S : WireSys C} {T X : C} {q : Ω → RankPP C}

namespace Roll

variable (R : Roll S T q)

/-- Basic properties of tax. -/
structure Sound : Prop where
  sup {X x y} (hx : R.H.mem x) (hy : R.H.mem y) (z) (u v : (q z).pred X) :
    R.tax z (x ⊔ y) (u ⊔ v) ≤ R.tax z x u + R.tax z y v
  inf {X x y} (hx : R.H.mem x) (hy : R.H.mem y) (z) (u v : (q z).pred X) :
    R.tax z (x ⊓ y) (u ⊓ v) ≤ R.tax z x u + R.tax z y v
  map {X Y} (f : Mor X Y) {x} (hx : R.H.mem x) (z) (u) :
    R.tax z (S.map (f ▷ₐ R.W) x) ((q z).map f u) ≤ R.tax z x u
  pre {X Y} (f : Mor X Y) {x} (hx : R.H.mem x) (z) (u) :
    R.tax z (S.pre (f ▷ₐ R.W) x) ((q z).pre f u) ≤ R.tax z x u
  shift {X x} (hx : R.H.mem x) (z) (u v : (q z).pred X) :
    R.tax z x v ≤ R.tax z x u + gap u v

theorem Sound.fee {R : Roll S T q} (s : R.Sound) {x} (hx : R.H.mem x)
    (z) (u : (q z).pred X) :
    R.tax z x ⊥ ≤ R.tax z x u + rk u := by
  simpa only [gap, inf_bot_eq, RankPP.rk_bot, sub_zero] using s.shift hx z u ⊥

/-- Pull a wide predicate to the narrow tape. -/
def front (x : S.pred (X ⊗ₒ R.W)) : S.pred (X ⊗ₒ T) :=
  S.pre (X ◁ₐ R.ρ) x

def Fills (x : S.pred (X ⊗ₒ R.W)) : Prop :=
  S.map (X ◁ₐ R.ρ) ⊤ ⊔ x = ⊤

variable [MeasurableSpace Ω]

/-- A wide clear witness costing at most ε in comparison to targets. -/
structure Budget (μ : Measure Ω) (x : S.pred (X ⊗ₒ R.W))
    (u : ∀ z, (q z).pred X) (ε : ℝ) : Prop where
  mem : R.H.mem x
  cover : ∃ g : Ω → ℝ, Integrable g μ ∧
    (∀ᵐ z ∂μ, R.tax z x (u z) ≤ g z) ∧ ∫ z, g z ∂μ ≤ ε

def Bridge (μ : Measure Ω) (a : S.pred (X ⊗ₒ T))
    (u : ∀ z, (q z).pred X) (ε : ℝ) : Prop :=
  ∃ x, gap a (R.front x) ≤ ε ∧ R.Budget μ x u ε

/-- Wide lower bound, at a wire X for base b. -/
def Lower (μ : Measure Ω) (r : ℝ) (X : C) (b ε : ℝ) : Prop :=
  ∀ x : S.pred (X ⊗ₒ R.W), R.H.mem x →
    ∃ g : Ω → ℝ, Integrable g μ ∧
      (∀ᵐ z ∂μ, g z ≤ R.tax z x ⊥) ∧
      rk x ≤ b + (S.mass R.W - S.mass T) * S.mass X + r * (∫ z, g z ∂μ) + ε

/-- Wide witness filling the aperture. -/
def ClosedGap (μ : Measure Ω) (X : C) (ε : ℝ) : Prop :=
  ∃ x : S.pred (X ⊗ₒ R.W), R.Fills x ∧ R.Budget μ x (fun _ => ⊥) ε

end Roll

variable [MeasurableSpace Ω]

/-- A family of rolls going out along a filter. -/
structure RollFlow (S : WireSys C) (T : C) (μ : Measure Ω) (q : Ω → RankPP C) where
  rolls : Filter (Roll S T q)
  r : ℝ
  base : C → ℝ

namespace RollFlow

variable {μ : Measure Ω} (F : RollFlow S T μ q)

/-- Lower bound assumptions. -/
structure Safe : Prop where
  r_pos : 0 < F.r
  ne : F.rolls.NeBot
  sound : ∀ᶠ R in F.rolls, R.Sound
  lower (X : C) (ε : ℝ) : 0 < ε → ∀ᶠ R in F.rolls, R.Lower μ F.r X (F.base X) ε

/-- Lower bound and gap closure assumptions. -/
structure Strong : Prop extends F.Safe where
  closed (X : C) (ε : ℝ) : 0 < ε → ∀ᶠ R in F.rolls, R.ClosedGap μ X ε

/-- Can travel from narrow tape predicate a to target family u
via wide witnesses with arbitrarily small charges. -/
def Travels (a : S.pred (X ⊗ₒ T)) (u : ∀ z, (q z).pred X) : Prop :=
  ∀ ε > 0, ∀ᶠ R in F.rolls, R.Bridge μ a u ε

end RollFlow
end OAI.NumberTheory.Langlands.FundamentalCurve
