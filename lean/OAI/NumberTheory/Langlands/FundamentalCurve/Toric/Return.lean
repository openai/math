module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ComponentGauge
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Toric return

Internal formulation of Theorem `fc:component:return:return`. The parameters are

* `S` frame ray (of a finite quotient);
* the set `σ` of good split primes, omitting r;
* horizontal binary axes and bracket packets.

For p and q the local conditions are expressed using the *untwisted*
bundle (the ray only changes at r); the local bracket packet is specified
as specialization of the generic one. Return I is quantified directly,
equivalently one may take sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp

/-- Reduction on [−t,0]. -/
def sp {R : Arith} (v : R.Place) (t : ℝ) (E : R.Bundle) (U : E.Cut) :=
  v.canSpec.sp (-t) 0 E U

/-- Gap at most ε (relative to the first cut), on reduction. -/
def CloseTo {R : Arith} (v : R.Place) (t : ℝ) (E : R.Bundle)
    (U V : E.Cut) (ε : ℝ) : Prop :=
  (1 - ε) * v.len (sp v t E U).obj ≤ v.len (sp v t E U ⊓ sp v t E V).obj

/-- The torus identity (called O in the manuscript). -/
def idSite : Toric.Site := .ofDyad 1

variable {B : Base} {G : Type} [Finite G]

/-- Subbundle cheap for the r-twist, returning near identity at p. -/
structure Back {w : ℝ} (H : HB B.R w) (S : SectorRay B G)
    (p : Nat.Primes) (c : ℝ) (U : H.E.Cut)
    (s t d ε : ℝ) : Prop where
  rational : (H.twist S c).Rational U
  pos : 0 < B.R.rank U.obj
  cheap : ((-s * B.R.rank U.obj : ℝ) : EReal) ≤ (H.twist S c).d U
  close : CloseTo (B.prime p) t H.E U (H.pkt idSite d) ε

structure Admissible {w : ℝ} (H : HB B.R w) (S : SectorRay B G)
    (p : Nat.Primes) (R c : ℝ) (U : H.E.Cut) : Prop
    extends Back H S p c U (1 / 10^40 * R * w) (1 / 10^13 * R * w)
      (1 / 10^8 * w) (1 / 10^27) where
  rank : 1 / 10^41 * w ≤ B.R.rank U.obj

abbrev Axes (R : Arith) := (w : ℝ) → HB R w

abbrev BrPkt {R : Arith} (H : Axes R) :=
  (w z : ℝ) → ℕ → ℝ → ((H w).E.tensor (H z).E).Cut

def ReturnI (H : Axes B.R) (S : SectorRay B G) (σ : Set Nat.Primes) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ W : ℕ, 0 < W ∧ ∀ M : ℝ, 0 < M →
      ∃ p ∈ σ, M ≤ (p.val : ℝ) ∧
      ∃ (R : ℝ) (c : ℤ), M ≤ R ∧ M * R ≤ |(c : ℝ)| ∧
        ∃ U, Back (H W) S p c U (M⁻¹ * R * W) (R * W) (δ * W) M⁻¹

def Compared (H : Axes B.R) (D : BrPkt H) (S : SectorRay B G)
    (p : Nat.Primes) (R c : ℝ) (n : ℕ) (ρ : ℝ) (q : Nat.Primes) : Prop :=
  let z := ((q.val * n : ℕ) : ℝ)
  ∀ U V, Admissible (H n) S p R c U → Admissible (H z) S p R c V →
    CloseTo (B.prime q) (ρ * Real.log q.val) ((H n).E.tensor (H z).E)
      (U.tensor V) (D n z q.val (0.03 * n)) 0.02

open Filter

def ReturnII (H : Axes B.R) (D : BrPkt H) (S : SectorRay B G)
    (σ : Set Nat.Primes) : Prop :=
  ∀ᶠ R in atTop, ∀ p ∈ σ, ∀ (c : ℤ) (n : ℕ), 0 < n →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 10^4 ∧
      ∀ᶠ q in cofinite, q ∈ σ → Compared H D S p R c n ρ q

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
