module

public import OAI.NumberTheory.Langlands.Noise.API
public import OAI.NumberTheory.Langlands.Noise.Channel
public import OAI.NumberTheory.Langlands.Noise.Window
public import OAI.Probability.Langlands.Cov.Size

/-!
# Interface for thermal proof: clouds

A family of word noise distributions with covariance and window parameter,
and concrete simulation functions. It defines a thermal palette. Cloud
conditions are all at the finite alphabet level (no entropy geometry).
`Clouds` will be proved by lattice Gaussians. The implication
`Clouds → Thermal` (with channel laws) uses interval averaging and calibration.

The window parameter `t` runs over `[left, right]`. `reach` is a wider
range than `bound`, to allow intermediate shears in calibration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open ArithmeticGeometry.Langlands

open EN Lab Probability.Langlands.Cov Filter
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

structure Cloud (S : Setup E K) (k D : ℕ) where
  lin : ℂ → Word K k → Word K k
  corr : ℕ → ℕ → E → Word K k → Word K k
  noise {ι : Type} [Fintype ι] (l : ι → ℕ) (Q : Point ι) (t : ℝ) : FinLaw (ι → Word K k)

namespace Cloud

def left (k : ℕ) : ℝ := (k : ℝ) ^ (0.9 : ℝ)
variable (K) in
def right (k : ℕ) : ℝ := mass K k / 2 - left k

def stretch (k : ℕ) : ℝ := (k : ℝ) ^ (0.874 : ℝ)

def reach (k : ℕ) : ℝ := Real.exp (stretch k)

def haze (k : ℕ) : ℝ := Real.exp (-((k : ℝ) ^ (0.84 : ℝ)))

def budget (k : ℕ) : ℝ := (k : ℝ) ^ (0.92 : ℝ)

def Concentrated {Ω : Type} (k : ℕ) (p : FinLaw Ω) : Prop :=
  ∃ s : Finset Ω, p.prob {x | x ∉ s} ≤ haze k ∧ (s.card : ℝ) ≤ Real.exp (budget k)

def Diffuse {Ω : Type} (k : ℕ) (p : FinLaw Ω) : Prop :=
  ∀ x, p x ≤ Real.exp (budget k) / Nat.card Ω

variable {S : Setup E K} {k D : ℕ} (C : Cloud S k D) {ι : Type} [Fintype ι]

local notation "A" => Word K k

def channel (l : ι → ℕ) (Q : Point ι) (t : ℝ) : Channel (ι → A) (ι → A) :=
  .additive (C.noise l Q t)

def leaf (G : Geo finiteKit) (l : ι → ℕ) (Q : Point ι) (t : ℝ) :
    State G (stack ι A) :=
  (C.channel l Q t).state G

def palette : Palette S k D where
  lin := C.lin
  corr := C.corr
  profile G _ _ l Q := window (left k) (right K k) (C.leaf G l Q)

/-- Operation for one coefficient, including wider range linear simulation. -/
inductive Tip (i j : ℕ) : ℂ → (A → A) → Prop where
  | zero : Tip i j 0 0
  | arrow {z f} : C.palette.Arrow i j z f → Tip i j z f
  | lin {z : ℂ} : ‖z‖ ≤ reach k → Tip i j z (C.lin z)
  | neg {z f} : Tip i j z f → Tip i j (-z) (-f)

/-- Implemented by adding entrywise operations. -/
def Move [DecidableEq ι] (l : ι → ℕ) (F : Frame ι) (e : Gate (stack ι A) (stack ι A)) :
    Prop :=
  ∃ f : ι → ι → A → A,
    (∀ j i, C.Tip (l i) (l j) (((F : Matrix ι ι ℂ) - 1) j i) (f j i)) ∧
    ∀ (x : ι → A) j, e x j = x j + ∑ i, f j i (x i)

structure Identities : Prop where
  lin_zero (x) : C.lin 0 x = 0
  lin_apply_zero (z) : C.lin z 0 = 0
  corr_apply_zero (i j c) : C.corr i j c 0 = 0
  continuous {ι : Type} [Fintype ι] (l : ι → ℕ) : Continuous (Function.uncurry (C.noise l))
  even {ι : Type} [Fintype ι] (l : ι → ℕ) (Q : Point ι) (t) (x) :
    C.noise l Q t (-x) = C.noise l Q t x
  reindex {ι κ : Type} [Fintype ι] [Fintype κ]
      (l : ι → ℕ) (Q : Point ι) (t) (e : ι ≃ κ) (x) :
    C.noise (l ∘ e.symm) (Q.reindex e) t (x ∘ e.symm) = C.noise l Q t x
  prod {ι κ : Type} [Fintype ι] [Fintype κ]
      (l : ι → ℕ) (m : κ → ℕ) (Q : Point ι) (R : Point κ) (t x) :
    C.noise (Sum.elim l m) (Q.prod R) t x =
      C.noise l Q t (x ∘ Sum.inl) * C.noise m R t (x ∘ Sum.inr)
  shift {ι : Type} [Fintype ι] (l : ι → ℕ) (Q R : Point ι) (t s : ℝ)
      (h : R.val = Real.exp (2*s) • Q.val) :
    C.noise l R t = C.noise l Q (t+s)

structure Conditions (n : ℕ) : Prop extends C.Identities where
  clean : C.palette.Clean
  concentrated {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ n)
      {l : ι → ℕ} (hl : ∀ i, Level k (l i)) {Q} (hQ : SmallPt (reach k) Q)
      {t} (ht : |t - left k| ≤ stretch k) :
    Concentrated k (C.noise l Q t)
  diffuse {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ n)
      {l : ι → ℕ} (hl : ∀ i, Level k (l i)) {Q} (hQ : SmallPt (reach k) Q)
      {t} (ht : |t - right K k| ≤ stretch k) :
    Diffuse k (C.noise l Q t)
  tv {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ n)
      {l : ι → ℕ} (hl : ∀ i, Level k (l i)) {Q} (hQ : SmallPt (reach k) Q)
      {t} (ht : t ∈ Set.Icc (left k) (right K k))
      {F e} (hm : C.Move l F e) (hm' : C.Move l F⁻¹ e.symm) :
    ((C.channel l Q t).relabel e.toEquiv e.toEquiv).tv (C.channel l (F • Q) t) ≤ haze k

end Cloud

/-- Lattice noise existence target. -/
def Clouds : Prop :=
  ∀ {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (S : Setup E K) (n : ℕ), ∀ᶠ k in atTop, ∀ D, Den k D →
      ∃ C : Cloud S k D, C.Conditions n

end OAI.NumberTheory.Langlands.Noise
