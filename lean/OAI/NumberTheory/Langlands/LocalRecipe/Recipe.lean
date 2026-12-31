module

public import OAI.NumberTheory.Langlands.CoreBasic
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.DepthScale
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Recipe for a local-model limit

Paper 1, calculus:moderate and calculus:localmodel.

On input local cores, choose the depth units and evaluation laws.
Take sequences with bounded widths (in new units) and bounded
initial profiles (uniformly a.e. for the new laws).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology ENNReal

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]

/-- Parameters for a local-model limit. -/
structure LocalRecipe (U : UFrame I) (C : I → Ac.{v})
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
    where
  /-- Depth at stage `i`, corresponding to normalized depth `d`. -/
  depth (i : I) (d : ℝ) : ℝ
  positive : ∀ i, 0 < depth i 1
  depth_eq : ∀ i d, depth i d = depth i 1 * d
  law (i : I) : Measure (Eval (C i))
  prob : ∀ i, IsProbabilityMeasure (law i)

namespace LocalRecipe

attribute [instance] prob

variable (R : LocalRecipe U C)

theorem depth_strictMono (i : I) : StrictMono (R.depth i) := by
  intro a b h
  rw [R.depth_eq i a, R.depth_eq i b]
  exact mul_lt_mul_of_pos_left h (R.positive i)

theorem depth_mono (i : I) : Monotone (R.depth i) :=
  (R.depth_strictMono i).monotone

@[simp] theorem depth_zero (i : I) : R.depth i 0 = 0 :=
  (R.depth_eq i 0).trans (mul_zero _)

theorem depth_nonneg (i : I) {d : ℝ} (h : 0 ≤ d) : 0 ≤ R.depth i d :=
  (R.depth_zero i).symm.trans_le (R.depth_mono i h)

theorem depth_nonpos (i : I) {d : ℝ} (h : d ≤ 0) : R.depth i d ≤ 0 :=
  (R.depth_mono i h).trans_eq (R.depth_zero i)

theorem depth_pos (i : I) {d : ℝ} (h : 0 < d) : 0 < R.depth i d :=
  (R.depth_zero i).symm.trans_lt (R.depth_strictMono i h)

theorem depth_add (i : I) (a b : ℝ) :
    R.depth i (a+b) = R.depth i a + R.depth i b := by
  rw [R.depth_eq i (a+b), R.depth_eq i a, R.depth_eq i b, mul_add]

theorem depth_sub (i : I) (a b : ℝ) :
    R.depth i (a-b) = R.depth i a - R.depth i b := by
  rw [R.depth_eq i (a-b), R.depth_eq i a, R.depth_eq i b, mul_sub]

/-- Evaluated length in new units. -/
def scale (i : I) (e : Eval (C i)) : Length (C i) ℝ :=
  (evlen e).unitScale (R.positive i)

theorem scale_apply (i : I) (e : Eval (C i)) (X : C i) :
    R.scale i e X = evlen e X / R.depth i 1 := rfl

theorem continuous_scale (i : I) (X : C i) :
    Continuous (fun e => R.scale i e X) :=
  (continuous_evlen X).div_const _

theorem integrable_scale (i : I) (X : C i) :
    Integrable (fun e => R.scale i e X) (R.law i) :=
  (R.continuous_scale i X).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Average length in new units. -/
def mean (i : I) : Length (C i) ℝ where
  toFun X := ∫ e, R.scale i e X ∂R.law i
  zero := by simp only [Length.zero, integral_zero]
  add h := by
    simp only [Length.add _ h]
    exact integral_add (R.integrable_scale i _) (R.integrable_scale i _)
  nonneg X := integral_nonneg fun e => (R.scale i e).nonneg X

theorem mean_apply (i : I) (X : C i) :
    R.mean i X = ∫ e, R.scale i e X ∂R.law i := rfl

theorem mean_le (i : I) (X : C i) {b : ℝ} (h : ∀ᵐ e ∂R.law i, R.scale i e X ≤ b) :
    R.mean i X ≤ b := by
  calc
    _ ≤ ∫ _ : Eval (C i), b ∂R.law i :=
      integral_mono_ae (R.integrable_scale i X) (integrable_const _) h
    _ = _ := by simp

def Thin (x : ∀ i, C i) : Prop :=
  ∃ d, ∀ᶠ i in U.f, Killed (R.depth i d) (x i)

def Budget (x : ∀ i, C i) : Prop :=
  ∃ b, ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, (evlen e).profile (x i) 0 ≤ b

def Moderate (x : ∀ i, C i) : Prop :=
  R.Thin x ∧ R.Budget x

/-- No changes of depth or evaluations. -/
@[instance_reducible]
def standard (U : UFrame I) (C : I → Ac.{v})
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LocalCore (C i)] :
    LocalRecipe U C where
  depth _ d := d
  positive _ := zero_lt_one
  depth_eq _ _ := (one_mul _).symm
  law i := evalLaw (C i)
  prob _ := inferInstance

@[simp] theorem standard_depth (i : I) (d : ℝ) :
    (standard U C).depth i d = d := rfl

@[simp] theorem standard_mean (i : I) (X : C i) :
    (standard U C).mean i X = len (C i) X := by
  rw [mean_apply]
  simp only [scale_apply, standard_depth, div_one]
  exact integral_evlen X

/-- Keep laws, override depth units. -/
@[instance_reducible]
def withUnit (a : I → ℝ) (h : ∀ i, 0 < a i) : LocalRecipe U C where
  depth i d := a i * d
  positive i := by rw [mul_one]; exact h i
  depth_eq i d := by rw [mul_one]
  law := R.law
  prob := R.prob

@[simp] theorem withUnit_depth (a : I → ℝ) (h : ∀ i, 0 < a i) (i : I) (d : ℝ) :
    (R.withUnit a h).depth i d = a i * d := rfl

/-- Keep depth units, use single evaluations. -/
@[instance_reducible]
def atPoint (p : ∀ i, Eval (C i)) : LocalRecipe U C :=
  { R with law := fun i => Measure.dirac (p i), prob := fun _ => inferInstance }

@[simp] theorem atPoint_depth (p : ∀ i, Eval (C i)) (i : I) (d : ℝ) :
    (R.atPoint p).depth i d = R.depth i d := rfl

@[simp] theorem atPoint_mean (p : ∀ i, Eval (C i)) (i : I) (X : C i) :
    (R.atPoint p).mean i X = R.scale i (p i) X :=
  integral_dirac (fun e => R.scale i e X) (p i)

theorem atPoint_budget (p : ∀ i, Eval (C i)) (x : ∀ i, C i) :
    (R.atPoint p).Budget x ↔ ∃ b, ∀ᶠ i in U.f, (evlen (p i)).profile (x i) 0 ≤ b := by
  simp [Budget, atPoint]

/-- Copy the parameters along an index map. -/
@[instance_reducible]
def pull {J : Type*} (V : UFrame J) (r : J → I) : LocalRecipe V (fun j => C (r j)) where
  depth j := R.depth (r j)
  positive j := R.positive (r j)
  depth_eq j := R.depth_eq (r j)
  law j := R.law (r j)
  prob j := R.prob (r j)

end OAI.NumberTheory.Langlands.LocalRecipe
