module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Cheap
public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.Normalized
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Marker samples

Paper 8 exact response → slot tape interface. Score-level form of Gaussian markers:
many independent readings of the self-correspondence, with sign-paired real threshold
coordinates that are coherent through every specialization and crossing.

See also `Calibration` (trial format).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

namespace Samples

/-! ## Gaussian readings

Real component false, sine component true; the two components X,Y encode the complex
trial (X - i Y) / 2. Taking sign false reads as is; sign true reads the opposite.
-/

section

variable {A : Type} [CompleteLattice A] [Ranked A]

def sign : Bool → ℝ
  | false => 1
  | true => -1

def phase : Bool → ℂ
  | false => 1
  | true => Complex.I

/-- Gaussian combination certificate. Norm identity and pairings against both signs
imply the witness is the combination in flat (when we have a signed flat family). -/
def NormalCombo {ι : Type} (X : ι → Bool → Score2 A) (s : Finset ι) (a : ι → ℝ) : Prop :=
  ∃ W : Score2 A, W.nlaw = gaussianReal 0 (W.npair W).toNNReal ∧
    (∀ i ∈ s, ∀ b, W.npair (X i b) = ∑ j ∈ s, a j * (X j false).npair (X i b)) ∧
    W.npair W = ∑ i ∈ s, a i * W.npair (X i false)

abbrev Strip (A : Type) [CompleteLattice A] [Ranked A] :=
  (ℕ × Bool) → Bool → Score2 A

/-- Standard strip (one reading slot). -/
structure Standard (X : Strip A) : Prop where
  gram (i j b c) :
    (X i b).npair (X j c) = if i = j then 2 * sign b * sign c else 0
  normal (s a) : NormalCombo X s a

/-- Coupling property for a pair of standard strips. Only a few mixed combinations
are assumed Gaussian. This still determines second moments and the fourth moments
needed for empirical accuracy. -/
structure Coupling (ρ : ℂ) (X Y : Strip A) : Prop where
  gram (i j b c) :
    (X i b).npair (Y j c) =
      if i.1 = j.1 then 2 * sign b * sign c * (conj (phase i.2) * phase j.2 * ρ).re else 0
  normal (p q : Bool) (s : Finset ℕ) (a : ℕ → ℝ) :
    NormalCombo (fun (k : ℕ × Bool) => if k.2 then Y (k.1, q) else X (k.1, p))
      (s ×ˢ Finset.univ) (fun k => a k.1)

end

section

variable {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]

abbrev IntervalStrip (x : A) :=
  Strip (RankIcc (bot_le : ⊥ ≤ x))

def test {x : A} (X : IntervalStrip x) (i : ℕ × Bool) (b : Bool) (t : ℝ) : A :=
  ((X i b).ge t).val

end

/-! ## Sampling a tape -/

variable {R : Arith} {L : ℝ}

/-- Families of cuts on fitting slots: only behavior at rational slots matters. -/
abbrev Family (t : SlotScalar R L) := Box L → t.base.Cut

/-- One sublattice controls both global fees on each fixed slot (and shifts) and
the asymptotically sharp fees on thin probes. Closed under uniform relative rank
approximation on rational fitting slots. -/
structure Affordable (t : SlotScalar R L) (q : Probe L) (Cheap : Family t → Prop) : Prop where
  bot : Cheap ⊥
  slot : Cheap t.slot
  inf {X Y} : Cheap X → Cheap Y → Cheap (X ⊓ Y)
  sup {X Y} : Cheap X → Cheap Y → Cheap (X ⊔ Y)
  closed {X : Family t} : (∀ ε : ℝ, 0 < ε → ∃ Y, Cheap Y ∧ ∀ B : Box L, RatBox B →
    B.mass < t.width → rdist (X B) (Y B) ≤ ε * B.mass) → Cheap X
  scalar {B : Box L} : RatBox B → B.mass < t.width →
    ∃ M, ∀ n : ℤ, Paid t.base (t.slot (B.shift n)) (M * Real.exp n)
  uniform {X} : Cheap X → ∀ {B : Box L}, RatBox B → B.mass < t.width →
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n : ℤ, ∃ V ≤ t.slot (B.shift n),
      rdist V (X (B.shift n)) ≤ ε ∧ Paid t.base V (M * Real.exp n)
  efficient {X} : Cheap X → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in q.outer, ∀ n,
    let B := q.high (k,n)
    ∃ V ≤ t.slot B, rdist V (X B) ≤ ε * B.mass ∧
      Paid t.base V ((t.base.rank * (rk (X B) / B.mass) + ε) * q.beta (k,n))

variable [Arith.Coherent R] [Arith.Complete R]

structure Readings (P : PrimePlaces R) (L : ℝ) extends SlotScalar R L where
  gen : ∀ B, IntervalStrip (slot B)
  spec : ∀ p r B, IntervalStrip (P.sp p 0 r base (slot B))

variable {P : PrimePlaces R} (t : Readings P L)

structure Valid (q : Probe L) (s : Signal) : Prop
    extends t.toSlotScalar.Rich P s.good where
  standard {B : Box L} : B.mass < t.width → Standard (t.gen B)
  gen_mono {B C : Box L} : B ≤ C → C.mass < t.width →
    ∀ i b u, test (t.gen B) i b u ≤ test (t.gen C) i b u
  specializes {B : Box L} {p r} : B.mass < t.width → p ∈ s.good → 0 < r →
    Standard (t.spec p r B) ∧ ∀ i b u,
    P.sp p 0 r t.base (test (t.gen B) i b u) = test (t.spec p r B) i b u
  couples {B C : Box L} {p r j} :
    B.mass < t.width → C.mass < t.width → p ∈ s.good → Lens p j B C r →
      ∃ Y : IntervalStrip (P.sp p 0 r t.base (t.slot B)), Standard Y ∧
        Coupling (s.rho p j) (t.spec p r B) Y ∧
        (P.sp p 0 r t.base (t.slot B) ≤ P.sp p 0 r t.base (t.slot C)) ∧
        ∀ i b u, test Y i b u ≤ test (t.spec p r C) i b u
  affordable : ∃ Cheap, Affordable t.toSlotScalar q Cheap ∧
    ∀ i b u, Cheap (fun B => test (t.gen B) i b u)

structure Projects (t' : Readings P L) (f : Mor t.base.gen t'.base.gen) : Prop
    extends t.toSlotScalar.Projects t'.toSlotScalar f where
  gen {B : Box L} : B.mass < t'.width →
    ∀ i b u, f.push (test (t.gen B) i b u) = test (t'.gen B) i b u

end Samples

open Samples in
def HasSamples {R : Arith} [Arith.Coherent R] [Arith.Complete R]
    (P : PrimePlaces R) (s : Signal) : Prop :=
  ∃ (L : ℝ) (q : Probe L) (T : ℕ → Readings P L), q.Valid ∧
    (∀ n, Valid (T n) q s) ∧ (∀ n : ℕ, (T n).width = n + 1) ∧ (∀ n, (T n).mult = 1) ∧
    (∀ n m, n < m → ∃ f, Projects (T m) (T n) f)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
