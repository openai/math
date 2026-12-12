module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Interpolation on a shell

Paper 7, Lemma U-shell ("Interpolation at fixed order").
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation

open NumberField IsDedekindDomain TensorProduct

variable (F : Type) [Field F] [NumberField F]

/-- The multiplicative label space. -/
abbrev V := ℝ ⊗[ℤ] Additive Fˣ

abbrev Prime := HeightOneSpectrum (𝓞 F)

abbrev Slot (L : ℕ) := {i : InfinitePlace F × Fin (L-1) //
  i.1.IsComplex ∨ Odd (i.2.val + 2)}

variable {F}

def order (v : Prime F) (a : Fˣ) : ℤ := -WithZero.log (v.valuation F a)

def mark (a : Fˣ) : V F := 1 ⊗ₜ[ℤ] Additive.ofMul a

def trackRaw (v : Prime F) : Additive Fˣ →+ ℝ where
  toFun a := order v a.toMul
  map_zero' := by simp [order]
  map_add' a b := by
    simp only [order, toMul_add, Units.val_mul, map_mul]
    rw [WithZero.log_mul (by simp) (by simp), neg_add, Int.cast_add]

def track (v : Prime F) : V F →ₗ[ℝ] ℝ :=
  (trackRaw v).toIntLinearMap.liftBaseChange ℝ

/-- Real polynomiality via arbitrary multilinear forms. -/
inductive RealPoly {E : Type} [AddCommGroup E] [Module ℝ E] : (E → ℝ) → Prop
  | form (n : ℕ) (f : MultilinearMap ℝ (fun _ : Fin n => E) ℝ) :
      RealPoly (fun x => f (fun _ => x))
  | const (r : ℝ) : RealPoly (fun _ => r)
  | add {f g} : RealPoly f → RealPoly g → RealPoly (fun x => f x + g x)
  | mul {f g} : RealPoly f → RealPoly g → RealPoly (fun x => f x * g x)

def li (n : ℕ) (z : ℂ) : ℂ := ∑' k : ℕ, z^(k+1) / ((k:ℂ)+1)^n

open PowerSeries in
def betas := rescale (2:ℝ) (bernoulliPowerSeries ℝ)

def beta (n : ℕ) := PowerSeries.coeff n betas

def raw (j : ℕ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range j, beta r * (Real.log ‖z‖ : ℂ)^r * li (j-r) z

/-- Classical single-valued polylogarithm, here needed *only*
in a neighborhood of 1/2. -/
def single (j : ℕ) (z : ℂ) : ℝ :=
  if Odd j then (raw j z).re else (raw j z).im

def archList (L : ℕ) (σ : InfinitePlace F → F →+* ℂ) (a : F) (i : Slot F L) : ℝ :=
  single (i.val.2.val + 2) (σ i.val.1 a)

structure OnShell (v : Prime F) (t : ℕ) (x y : V F) : Prop where
  shell : track v x = t
  complementary : track v y = 0
  locus (w : Prime F) (ne : w ≠ v) :
    track w x * track w y * (track w x - track w y) = 0

/-- Interpolation on a valuation shell (Paper 7 Lemma U-shell).
Also records the order, normalization and convergence conventions.
Disk neighborhoods: any radius, hence arbitrarily small. -/
structure Interpolation : Prop where
  interpolation
      (F : Type) [Field F] [NumberField F] (v : Prime F)
      (σ : InfinitePlace F → F →+* ℂ)
      (hσ : ∀ w, InfinitePlace.mk (σ w) = w)
      (L : ℕ) (hL : 2 ≤ L)
      (r : ℝ) (hr : 0 < r) (small : r ≤ 1/4)
      (t : ℕ) (ht : 0 < t) (multiple : 2 * NumberField.classNumber F ∣ t)
      (p : (V F × V F) × (Slot F L → ℝ) → ℝ)
      (poly : RealPoly p)
      (test : ∀ a b : Fˣ, (a : F) + b = 1 → order v a = t →
        (∀ w, dist (σ w a) (1/2) < r) →
        p ((mark a, mark b), archList L σ a) = 0)
      (x y : V F) (where_ : OnShell v t x y)
      (z : Slot F L → ℝ) :
      p ((x, y), z) = 0
  track_mark (F : Type) [Field F] [NumberField F] (v : Prime F) (a : Fˣ) :
      track v (mark a) = order v a
  normalization : betas *
      (PowerSeries.rescale (2:ℝ) (PowerSeries.exp ℝ) - 1) = 2 * PowerSeries.X
  convergence (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun k : ℕ => z^(k+1) / ((k:ℂ)+1)^n) (li n z)

end OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation
