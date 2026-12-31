module

public import OAI.Probability.Langlands.CovarianceProducts
public import OAI.Probability.Langlands.CovarianceLogVolume
public import OAI.Probability.Langlands.Cov.Ray
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Response theorem interface

For Paper 9 sw-calibration C2. Metric and traces unnormalized here;
the cost too should be unnormalized, with convex sign.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Lipschitz with explicit constant. -/
def Lip (r : ℝ) (f : Point ι → ℝ) : Prop :=
  ∀ P Q, |f Q - f P| ≤ r * dist P Q

/-- Dummy extension at auxiliary temperature `t`, normalized on split inputs. -/
structure Dummy (f : Point ι → ℝ) (t : ℝ) (g : Point (ι ⊕ κ) → ℝ) : Prop where
  lip : ∃ r, Lip r g
  split (P : Point ι) (Q : Point κ) : g (P.prod Q) = f P + t * logVol Q

/-- Temperature test along heating of full rank rows. -/
def HotBound (f : Point ι → ℝ) (t : ℝ) (A : Matrix κ ι ℂ) : Prop :=
  ∀ (F : Frame ι) (H : Herm ι),
    RowProj (A * (F : Matrix ι ι ℂ)) H →
    ∀ s : ℝ, 0 ≤ s → f (ray F (-H) s) - f (F • (1 : Point ι)) ≤ -t * s * Fintype.card κ

/-- Temperature test along cooling of full rank columns. -/
def ColdBound (f : Point ι → ℝ) (t : ℝ) (A : Matrix ι κ ℂ) : Prop :=
  ∀ (F : Frame ι) (H : Herm ι),
    RowProj (((F : Matrix ι ι ℂ)⁻¹ * A)ᴴ) H →
    ∀ s : ℝ, 0 ≤ s → f (ray F H s) - f (F • (1 : Point ι)) ≤ t * s * Fintype.card κ

/-- Two dummy temperatures, plus another dummy extension of the colder
cost for the monotonicity step. -/
def HasLever (f : Point ι → ℝ) (d : ℝ) : Prop :=
  0 ≤ d ∧
  (∀ P Q : Point ι, ∀ s ∈ Set.Icc (0:ℝ) 1,
    f (line P Q s) ≤ (1-s) * f P + s * f Q) ∧
  ∃ g h : Point (ι ⊕ ι) → ℝ,
    Dummy f 0 g ∧ Dummy f d h ∧
    Lip (d * Real.sqrt (Fintype.card ι)) (g - h) ∧
    HotBound (κ := ι) g 0 (Matrix.fromCols 1 1) ∧
    ColdBound (κ := ι) g 0 (Matrix.fromRows 0 1) ∧
    HotBound (κ := ι) h d (Matrix.fromCols 0 1) ∧
    ColdBound (κ := ι) h d (Matrix.fromRows 1 1) ∧
    ∃ u : Point ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → ℝ,
      Dummy g 0 u ∧ HotBound (κ := ι ⊕ ι) u 0 (Matrix.fromCols 1 1)

/-- Response in a given frame. -/
def response (f : Point ι → ℝ) (F : Frame ι) : Herm ι :=
  gradient (fun H ↦ f (F • exp H)) 0

/-- Cost differentiability and response compression. -/
class ResponseTheorems : Prop where
  hasGradient {ι : Type} [Fintype ι] [DecidableEq ι] {f : Point ι → ℝ} {d : ℝ}
    (hf : HasLever f d) (F : Frame ι) :
    HasGradientAt (fun H ↦ f (F • exp H)) (response f F) 0
  bounds {ι : Type} [Fintype ι] [DecidableEq ι] {f : Point ι → ℝ} {d : ℝ}
    (hf : HasLever f d) (F : Frame ι) :
    (response f F).val.PosSemidef ∧ (d • 1 - response f F).val.PosSemidef
  lower {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : Point ι → ℝ} {d t : ℝ} {g : Point (ι ⊕ κ) → ℝ} {C : Matrix κ ι ℂ}
    (hf : HasLever f d) (hg : Dummy f t g) (ht : HotBound g t (Matrix.fromCols C 1))
    (F : Frame ι) :
    let A := C * (F : Matrix ι ι ℂ)
    (A * (response f F - t • 1).val * Aᴴ).PosSemidef
  upper {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : Point ι → ℝ} {d t : ℝ} {g : Point (ι ⊕ κ) → ℝ} {S : Matrix ι κ ℂ}
    (hf : HasLever f d) (hg : Dummy f t g) (ht : ColdBound g t (Matrix.fromRows S 1))
    (F : Frame ι) :
    let A := (F : Matrix ι ι ℂ)⁻¹ * S
    (Aᴴ * (t • 1 - response f F).val * A).PosSemidef

end OAI.Probability.Langlands.Cov
