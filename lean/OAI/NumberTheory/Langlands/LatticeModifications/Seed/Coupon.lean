module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Exhibit

/-!
# Charging a coupon

Arrays indexed by groups, each group with a packet of entries.
Steps are in *spend* coordinates (higher means **smaller** cut). Rules:

* The global coupon wants credit per group for raising all the offers
  from spend `down + step` to `down`, with `down` group-dependent.
* The worker side can charge a fee relative to any target entry
  (differs per target group, **not** per target entry). It costs
  `slip` more to actually put through the target entry.
* The scanner side: at any group, after the fees relative to that
  group, there is a common denominator muting all the *low*
  offers of that group and even the *high* offers in all competing
  groups. Relative to this denominator it gains the targeted amount
  from its own *high* offers.
* Then the coupon gains the targeted amount up to errors, even if
  every target had to be tested by a **different** worker probe.
  The slip cost is only charged *once* per entry. In addition there
  are supersmall tolerances (muting, worker), which can afford to
  accumulate quadratically.

For P4 `rates:switch`, `box:initial`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open Rates
open scoped Ac

/-- Price table. -/
structure Coupon (G : Type*) where
  step : ℝ
  down : G → ℝ
  fee : G → G → ℝ
  step_pos : 0 < step
  down_nn g : 0 ≤ down g
  fee_nn g k : 0 ≤ fee g k

namespace Coupon

variable {G I : Type*} (q : Coupon G)

/-- High spend after fee. -/
def plus (g k : G) : ℝ := q.fee g k + q.down k

lemma plus_nn (g k) : 0 ≤ q.plus g k :=
  add_nonneg (q.fee_nn ..) (q.down_nn _)

open Classical in
/-- Spend after fee to mute (low in own group, high in competing groups). -/
def mute (g k : G) : ℝ := q.plus g k + if g = k then q.step else 0

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] {X : C}

structure Trial [Fintype I] (x : G × I → Sb X) (p K err : ℝ) : Prop where
  mass : 0 ≤ p
  cap i : thick (x i) ≤ p
  noise : 0 ≤ err
  gain (g : G) : ∃ D,
    (∀ i, gap (spend (q.mute g i.1) (x i)) D ≤ p * err) ∧
    p * K * q.step ≤ gap (Finset.univ.sup fun i => spend (q.plus g g) (x (g,i))) D

variable [Fintype G] [Fintype I]

structure Stakes [SemTensor C]
    (H : ℝ) (w : G × I → Sb X) (m slip toll : ℝ) : Prop where
  mass : 0 ≤ m
  slide : 0 ≤ slip
  noise : 0 ≤ toll
  pays (i : G × I) : ∃ u, u i ≤ q.fee i.1 i.1 + slip ∧
    Pays H w m (fun j => q.fee i.1 j.1) u (m * toll)

/-- Slack condition. Units normalized by both masses. -/
def Balanced (I : Type*) [Fintype I] (K err slip toll δ : ℝ) : Prop :=
  (Fintype.card I : ℝ) * (slip + Fintype.card (G × I) * (err + 2 * toll)) ≤ δ * K * q.step

end Coupon
end OAI.NumberTheory.Langlands.LatticeModifications.Seed
