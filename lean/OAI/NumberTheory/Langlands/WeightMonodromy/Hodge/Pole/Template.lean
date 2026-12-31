module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Weight
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Mix
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCFrame

/-!
# Padé templates

Fixing a frame F (and thus Taylor coefficients U), a template asks to
produce at the ends of a trial

* a scalar piece proportional to q(X) θ
* a matrix piece proportional to t^r (q(X) θ ρ - X^n Ω ρ).

Here X=χ−1 and ρ is the representation matrix, both evaluated at the Galois
element at that end.

Given n and r, we ask that through order N, the coefficients with U in
place of ρ can cancel the poles arising from using a simple-pole proxy for X.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF

lemma mapMatrix_smul {K R S d : Type} [CommSemiring K] [Semiring R] [Semiring S]
    [Algebra K R] [Algebra K S] [Fintype d] [DecidableEq d]
    (f : R →ₐ[K] S) (a : R) (M : Matrix d d R) :
    f.mapMatrix (a • M) = f a • f.mapMatrix M :=
  Matrix.ext fun i j => map_mul f a (M i j)

variable [Theory] {p : ℕ} [Fact p.Prime]

open ArithmeticGeometry.Langlands.Sen.CC

variable (p) in
structure Template (d : Type) where
  w : Grade
  L : ℕ
  q : ℕ → ℚ_[p]
  θ : Plus p
  Ω : Matrix d d (Plus p)
  low : Low q L
  ne : θ ≠ 0
  eig : Eig w θ
  dvd : T p ^ L ∣ θ
  eig_defect (i j) : Eig w (Ω i j)

/-- Divisibility of a matrix by a scalar. -/
def Splits {d S : Type} [CommRing S] (a : S) (M : Matrix d d S) : Prop :=
  ∀ i j, a ∣ M i j

variable {d : Type} [Fintype d] [DecidableEq d] {b : Band p} (F : Frame b d)

namespace Template

/-- Cancellation condition through order N. -/
structure Cancels (P : Template p d) (r n N : ℕ) : Prop where
  low : P.L ≤ N
  target : n ≤ N
  splits (i : ℕ) (hi : i < P.w.h) (k : ℕ) (hk : k ≤ N) :
    Splits (t p (Cp p) b.I ^ k)
      (sheet b.I i (T p ^ r * P.θ) • mix P.q F.U k -
        (T p ^ r • P.Ω).map (sheet b.I i) * mix (spike n : ℕ → ℚ_[p]) F.U k)

end Template

open Filter in
/-- Pairs for W. The Padé target order n is k * s;
the saving is s. -/
def TemplatesW : Prop :=
  ∃ k : ℕ, 1 < k ∧ ∀ᶠ s : ℕ in atTop,
    let n := k*s
    ∃ P R : Template p d,
      P.Cancels F 0 n (n+s) ∧ R.Cancels F 0 n (n+s) ∧
      P.Ω = 0 ∧ R.Ω ≠ 0 ∧
      P.w.slope ≤ (k-1 : ℝ)*s ∧ R.w.slope ≤ (k-1 : ℝ)*s

/-- A common pair for E; the saving is 1/h (or more). -/
def TemplatesE : Prop :=
  ∃ l M h : ℕ, 0 < l ∧ l ≤ M ∧ 0 < h ∧
    ∃ P R : Template p d,
      P.Ω = 0 ∧ R.Ω ≠ 0 ∧
      P.w.slope ≤ l ∧ R.w.slope + 1/h ≤ l ∧
      ∀ n ≥ M, Even n →
        R.Cancels F (n-l) n n ∧ ∀ N > n, P.Cancels F (n-l) n N

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
