module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.HilbertWindows
public import OAI.NumberTheory.Transcendence.TateAlgebra.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Analytic.Basic

/-!
# Coordinates and equations for the approximation statements

* Scales/subpower are ordinary sequences.
* Equations include trivial equations T−A for the selected coordinates.
* Roots can be taken in any ring.
* For a p-adic chart we take series **even on the closed disk**
  (Tate algebra of actual radius). This gives analytic sections on
  the open disk simply by restriction. We work with actual values and
  Gauss norm estimates.

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Filter MvPolynomial

/-! ## Scales and smallness -/

structure Stage where
  k : ℕ → ℝ
  two (n : ℕ) : 2 ≤ k n
  grows : Tendsto k atTop atTop

namespace Stage

variable (s : Stage)

/-- Subpower growth. -/
def Little {V : Type*} [Norm V] (f : ℕ → V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖f n‖ ≤ s.k n ^ ε

/-- Decay to precision exp(-K^(1-o(1))). -/
def Faint {V : Type*} [Norm V] (f : ℕ → V) : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, ‖f n‖ ≤ Real.exp (-(s.k n ^ t))

def Dyadic : Prop :=
  ∀ n, ∃ m : ℕ, s.k n = 2 ^ m

def reindex (t : ℕ → ℕ) (ht : Tendsto t atTop atTop) : Stage where
  k n := s.k (t n)
  two n := s.two (t n)
  grows := s.grows.comp ht

end Stage

variable {ι σ F : Type}

/-- A bound on common field degree and absolute logarithmic
height. (For low bit size, list complexity such as degree
must be bounded separately.) -/
def Low [Field F] [CharZero F] (q : ℝ) (x : ι → F) : Prop :=
  ∃ E : IntermediateField ℚ F, FiniteDimensional ℚ E ∧
    (Module.finrank ℚ E : ℝ) ≤ q ∧
    (∀ i, x i ∈ E) ∧ (∀ i, Arith.height (x i) ≤ q)

/-- Bit cost bound for polynomials. -/
def LowPoly [Field F] [CharZero F] (q : ℝ) (P : MvPolynomial σ F) : Prop :=
  (P.totalDegree : ℝ) ≤ q ∧ Low q (fun d => P.coeff d)

/-! ## Simultaneous root equations -/

structure Equations (idx : σ → ι) where
  P : ι → MvPolynomial (Option σ) ℤ
  selected (j) : P (idx j) = X none - X (some j)

variable {idx : σ → ι}

namespace Equations

variable (e : Equations idx) {R : Type} [CommRing R]

def univar (i : ι) : Polynomial (MvPolynomial σ ℤ) :=
  optionEquivLeft ℤ σ (e.P i)

def lead (i : ι) := (e.univar i).leadingCoeff

def res (i : ι) := Polynomial.resultant (e.univar i) (Polynomial.derivative (e.univar i))

def deg (i : ι) := (e.univar i).natDegree

def Bounded (q : ℝ) : Prop :=
  ∀ i, SizeBound q (e.P i)

/-- Primitive irreducible with positive last degree. -/
def Fresh : Prop :=
  ∀ i, Irreducible (e.P i) ∧ 0 < e.deg i

/-- Value of one equation at parameters A, last value t. -/
def value (i : ι) (A : σ → R) (t : R) : R :=
  aeval (fun j => Option.elim j t A) (e.P i)

variable [Fintype ι]

/-- Defining the good open. -/
def D : MvPolynomial σ ℤ :=
  ∏ i, e.lead i * e.res i

def degree : ℕ :=
  ∏ i, e.deg i

/-- A point of the open. -/
def Good (A : σ → R) : Prop :=
  IsUnit (aeval A e.D)

/-- The simultaneous root cover as a functor of points. -/
structure Solves (A : σ → R) (b : ι → R) : Prop where
  good : e.Good A
  value (i) : e.value i A (b i) = 0

/-- Cost bounds, applying to points anywhere on the root cover. -/
structure Costs (q : ℝ) : Prop where
  bounded : e.Bounded q
  bound_D : SizeBound q e.D
  degree : (e.degree : ℝ) ≤ q
  height {L : Type} [Field L] [NumberField L] {A : σ → L} {b : ι → L}
      (h : e.Solves A b) :
    1 + Arith.affineHeight b ≤ q * (1 + Arith.affineHeight A)

end Equations

/-! ## Diophantine estimates -/

variable [Fintype ι] [Fintype σ]

/-- Input to the algebraic branch lemma. The center separation
holds with a fixed κ; independent approximate root equations. -/
structure Seed [NormedField F] (s : Stage) (x : ι → F)
    (κ : ℝ) (e : ℕ → Equations idx) : Prop where
  inj : Function.Injective idx
  mem : κ ∈ Set.Ioo (0 : ℝ) 1
  sep (n) : Separates (x ∘ idx) κ (s.k n)
  size : ∃ q : ℕ → ℝ, s.Little q ∧ ∀ n, (e n).Bounded (q n)
  fresh (n) : (e n).Fresh
  close (i) : s.Faint (fun n => (e n).value i (x ∘ idx) (x i))

/-- The two gap assertions separately. -/
def RootGap [NormedField F] [CharZero F] (a : σ → F)
    (K q bound : ℝ) : Prop :=
  ∀ P : MvPolynomial (Option σ) F, LowPoly q P → P ≠ 0 →
    ∀ A ∈ omega a K, ∀ t : F, t ≠ 0 →
      eval (fun j => Option.elim j t A) P = 0 → bound ≤ ‖t‖

def ValueGap [NormedField F] [CharZero F] (idx : σ → ι) (a : σ → F)
    (K q bound : ℝ) : Prop :=
  ∀ e : Equations idx, e.Bounded q →
    ∀ A ∈ omega a K, ∀ b : ι → F, e.Solves A b →
      ∀ P : MvPolynomial ι F, LowPoly q P → eval b P ≠ 0 →
        bound ≤ ‖eval b P‖

/-! ## Coordinates on a fine disk -/

def radius (K : ℝ) : TateAlgebra.Radius :=
  ⟨Real.exp (-K), Real.exp_pos _⟩

section
variable [NontriviallyNormedField F] [IsUltrametricDist F]

def tconst {K : ℝ} : F →+* TateAlgebra.T σ F (radius K) :=
  algebraMap F _

def tcoord (K : ℝ) (a : σ → F) (j : σ) : TateAlgebra.T σ F (radius K) :=
  tconst (a j) + TateAlgebra.T.X j

/-- Coordinates solving the root equations in a Tate algebra.
Closeness uses the Gauss norm. -/
def CoordsFinite (x : ι → F) (e : Equations idx)
    (K err : ℝ) : Prop :=
  ∃ b : ι → TateAlgebra.T σ F (radius K),
    e.Solves (tcoord K (x ∘ idx)) b ∧ ∀ i, ‖b i - tconst (x i)‖ ≤ err
end

/-- Coordinates solving the root equations on an open disk. -/
def CoordsComplex (x : ι → ℂ) (e : Equations idx)
    (K err : ℝ) : Prop :=
  ∃ b : (σ → ℂ) → ι → ℂ, AnalyticOnNhd ℂ b (omega (x ∘ idx) K) ∧
    ∀ A ∈ omega (x ∘ idx) K, e.Solves A (b A) ∧ ‖b A - x‖ ≤ err

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
