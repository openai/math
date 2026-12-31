module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lower
public import OAI.NumberTheory.Langlands.TrimRAM
public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Packet/density interface

Costs on the evaluation side. Fractions therefore bound *deficits* on the
section side. Jet windows graded by total order. The magnifying regime is
obtained by going arbitrarily close to the vertex, taking pressure tangents at
differentiability points between depth bounds.

Paper 4, §§38,41. API for multiplier argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal

open MeasureTheory
open scoped BigOperators Pointwise

/-- A window of jets in dimension `d > 0` from order 0 up to order `L`, through
width `h`. -/
structure JetWidth (d : ℕ) (L h : ℝ) (α : Type*)
    [Lattice α] [BoundedOrder α] [Ranked α] [Lowers α] where
  d_pos : 0 < d
  L_pos : 0 < L
  h_pos : 0 < h
  u : ℝ
  u_pos : 0 < u
  J : ℝ → α
  mono : Monotone J
  top : J L = ⊤
  lower_eq : lower h (⊤ : α) = ⊥
  clip_eq {B t : ℝ} (hB : 0 ≤ B) (hBL : B ≤ L) (ht : 0 ≤ t) (hth : t ≤ h) :
    clip (J B) ⊥ t = t * (u * (B ^ d / d.factorial))

variable {d : ℕ} {L h : ℝ}
variable {α β γ : Type*}
  [Lattice α] [BoundedOrder α] [Ranked α] [Lowers α]
  [Lattice β] [BoundedOrder β] [Ranked β] [Lowers β]
  [Lattice γ] [BoundedOrder γ] [Ranked γ] [Lowers γ]

structure Partner (x : JetWidth d L h α) (y : JetWidth d L h β)
    (z : JetWidth d L h γ) (R : RAM αᵒᵈ βᵒᵈ γᵒᵈ) : Prop where
  cost {A B C} : 0 ≤ A → 0 ≤ B → C ≤ A + B → R.rel (x.J A) (y.J B) (z.J C)
  shift {a : α} {b : β} {c : γ} {s t : ℝ} :
    R.rel a b c → 0 ≤ s → 0 ≤ t →
      R.rel (OrderDual.toDual (lower s a)) (OrderDual.toDual (lower t b))
        (OrderDual.toDual (lower (s + t) c))

/-- Observe a cut in a band up to order `B`, at depth `t`. Its lowered cut
agrees with some other cut `focus` up to order `B`. -/
structure Shot (j : JetWidth d L h α) (B : ℝ) where
  lo : ℝ
  hi : ℝ
  a : α
  focus : α
  t : ℝ
  t' : ℝ
  B_pos : 0 < B
  lo_nonneg : 0 ≤ lo
  lo_hi : lo ≤ hi
  hi_le : hi ≤ B
  B_le : B ≤ L
  t_nonneg : 0 ≤ t
  lt : t < t'
  t'_le : t' ≤ h
  lo_a : j.J lo ≤ a
  a_hi : a ≤ j.J hi
  agree : focus ⊓ j.J B = lower t a

variable {I : Type*} [Fintype I]

/-- Recovered deficit fraction on the spectrum. The integral is squeezed
between the profile after `t'` and the profile to the left of `t`. -/
structure Print {j : JetWidth d L h α} {B : ℝ} (s : Shot j B)
    (p : (I → ℝ) → ℝ) : Prop where
  measurable : Measurable p
  nonneg (x) : 0 ≤ p x
  le_one (x) : p x ≤ 1
  zero {x} : x ∉ simplex 1 s.hi → p x = 0
  one {x} : x ∈ simplex 1 s.lo → p x = 1
  lower_bound : TailLE (lower s.t' s.a) ⊥ (j.u * ∫ x, p x)
  upper_bound {w} : 0 ≤ w → w ≤ s.t →
    (s.t - w) * (j.u * ∫ x, p x) ≤ gap (lower w s.a) (lower s.t s.a)

/-- Shape for spectral probes. -/
structure Aperture (I : Type*) [Fintype I] where
  q : Set (I → ℝ)
  compact : IsCompact q
  convex : Convex ℝ q
  vol_pos : 0 < volume.real q
  zero_mem : 0 ∈ q

def Aperture.packet (Q : Aperture I) (x : I → ℝ) (a : ℝ) : Set (I → ℝ) :=
  {x} + a • Q.q

structure Tolerance where
  ε : ℝ
  δ : ℝ
  N : ℕ
  ε_pos : 0 < ε
  δ_pos : 0 < δ

variable {ι : Type*} [Fintype ι]

/-- If slow cost is small then parent cost is at most fast cost plus tolerance.
For a wide bank, the *average* total cost dominates parent cost up to tolerance. -/
structure Pass (T : Tolerance) (x y : ι → ℝ) (z : ℝ) : Prop where
  single (i : ι) : y i ≤ T.δ → z ≤ x i + T.ε
  bank : T.N ≤ Fintype.card ι → z ≤ (𝔼 i, (x i + y i)) + T.ε

def PassOn (Q : Aperture I) (T : Tolerance) (A B : ℝ)
    (px py : ι → (I → ℝ) → ℝ) (pz : (I → ℝ) → ℝ) : Prop :=
  ∀ (x y : I → ℝ) (a b : ℝ), 0 < a → 0 < b → b < T.δ * a →
    Q.packet x a ⊆ interior (simplex 1 A) →
    Q.packet y b ⊆ interior (simplex 1 B) →
      Pass T (fun i => ⨍ v in Q.packet x a, px i v)
        (fun i => ⨍ v in Q.packet y b, py i v)
        (⨍ v in Q.packet (x + y) (a + b), pz v)

variable {X Y : ι → Type*}
  [∀ i, Lattice (X i)] [∀ i, BoundedOrder (X i)] [∀ i, Ranked (X i)] [∀ i, Lowers (X i)]
  [∀ i, Lattice (Y i)] [∀ i, BoundedOrder (Y i)] [∀ i, Ranked (Y i)] [∀ i, Lowers (Y i)]

/-- The density criterion for a bank of splits. Dimension indexed by `I`.
Practically `ι` nonempty. -/
structure DensityCriterion (I : Type*) [Fintype I] (T : Tolerance)
    (x : ∀ i, JetWidth (Fintype.card I) L h (X i)) (y : ∀ i, JetWidth (Fintype.card I) L h (Y i))
    (z : JetWidth (Fintype.card I) L h γ)
    (R : ∀ i, RAM (X i)ᵒᵈ (Y i)ᵒᵈ γᵒᵈ) : Prop where
  partner (i : ι) : Partner (x i) (y i) z (R i)
  recover {A B : ℝ} (sx : ∀ i, Shot (x i) A) (sy : ∀ i, Shot (y i) B) (sz : Shot z (A + B))
    (hr : ∀ i, (R i).rel (sx i).focus (sy i).focus sz.focus) :
    ∃ (Q : Aperture I) (px py : ι → (I → ℝ) → ℝ) (pz : (I → ℝ) → ℝ),
      (∀ i, Print (sx i) (px i)) ∧ (∀ i, Print (sy i) (py i)) ∧ Print sz pz ∧
      PassOn Q T A B px py pz

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal

