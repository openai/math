module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Finite Gaussian processes given by rows

This explicit model (row coefficients on a finite set) is convenient
for comparison arguments and widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory ProbabilityTheory

/-- A centered Gaussian process specified by its coefficient matrix on
a collection of standard iid Gaussian noises indexed by `Col`. -/
structure GaussianRows (I : Type) where
  Col : Type
  [finCol : Fintype Col]
  row : I → Col → ℝ

namespace GaussianRows

attribute [instance] finCol

/-- Standard product. -/
abbrev std (A : Type) [Fintype A] : Measure (A → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

variable {I J : Type} (X Y : GaussianRows I)

/-- Sample path from a given noise vector. -/
def draw (g : X.Col → ℝ) (i : I) : ℝ :=
  ∑ a, X.row i a * g a

@[fun_prop] theorem continuous_draw : Continuous X.draw :=
  continuous_pi fun i => by unfold draw; fun_prop

/-- Variance. -/
def var (i : I) : ℝ := ∑ a, X.row i a ^ 2

@[simp] theorem var_nonneg (i : I) : 0 ≤ X.var i := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Increment variance (variogram). -/
def inc (i j : I) : ℝ := ∑ a, (X.row i a - X.row j a)^2

@[simp] theorem inc_self (i : I) : X.inc i i = 0 := by simp [inc]

theorem inc_comm (i j : I) : X.inc i j = X.inc j i :=
  Finset.sum_congr rfl fun _ _ => sub_sq_comm ..

theorem inc_nonneg (i j : I) : 0 ≤ X.inc i j := Finset.sum_nonneg fun _ _ => sq_nonneg _

abbrev pull (f : J → I) : GaussianRows J where
  Col := X.Col
  row := fun j => X.row (f j)

@[simp] theorem inc_pull (f : J → I) (j k : J) :
    (X.pull f).inc j k = X.inc (f j) (f k) := rfl

/-- Independent concatenation. -/
abbrev cat : GaussianRows I where
  Col := X.Col ⊕ Y.Col
  row := fun i => Sum.elim (X.row i) (Y.row i)

@[simp] theorem var_cat (i : I) : (X.cat Y).var i = X.var i + Y.var i :=
  Fintype.sum_sum_type ..

@[simp] theorem inc_cat (i j : I) : (X.cat Y).inc i j = X.inc i j + Y.inc i j :=
  Fintype.sum_sum_type ..

theorem draw_cat (g : (X.Col ⊕ Y.Col) → ℝ) :
    (X.cat Y).draw g =
      X.draw (g ∘ Sum.inl) + Y.draw (g ∘ Sum.inr) :=
  funext fun _ => Fintype.sum_sum_type ..

abbrev scale (c : ℝ) : GaussianRows I where
  Col := X.Col
  row i a := c * X.row i a

@[simp] theorem var_scale (c : ℝ) (i : I) :
    (X.scale c).var i = c^2 * X.var i := by
  simp only [var, scale, mul_pow, Finset.mul_sum]

@[simp] theorem inc_scale (c : ℝ) (i j : I) :
    (X.scale c).inc i j = c^2 * X.inc i j := by
  simp only [inc, scale, ← mul_sub, mul_pow, Finset.mul_sum]

theorem draw_scale (c : ℝ) (g : X.Col → ℝ) :
    (X.scale c).draw g = c • X.draw g := by
  ext i
  simp [draw, scale, Finset.mul_sum, mul_assoc]

abbrev oneCol (x : I → ℝ) : GaussianRows I where
  Col := Unit
  row i _ := x i

@[simp] theorem var_oneCol (x : I → ℝ) (i : I) : (oneCol x).var i = x i ^ 2 :=
  Fintype.sum_unique ..

@[simp] theorem inc_oneCol (x : I → ℝ) (i j : I) :
    (oneCol x).inc i j = (x i - x j)^2 :=
  Fintype.sum_unique ..

theorem draw_oneCol (x : I → ℝ) (g : Unit → ℝ) :
    (oneCol x).draw g = g () • x :=
  funext fun _ => (Fintype.sum_unique ..).trans (mul_comm ..)

theorem map_dot {A : Type} [Fintype A] (x : A → ℝ) :
    (std A).map (fun g => ∑ a, x a * g a) =
      gaussianReal 0 (∑ a, x a ^ 2).toNNReal := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal, charFun_apply,
    integral_map (by exact Continuous.aemeasurable (by fun_prop)) (by fun_prop)]
  calc
    _ = ∫ g, ∏ a, Complex.exp (↑(inner ℝ (g a) (x a * t)) * Complex.I) ∂std A := by
      apply integral_congr_ae
      filter_upwards with g
      rw [← Complex.exp_sum]
      congr 1
      simp [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∏ a, charFun (gaussianReal 0 1) (x a * t) :=
      integral_fintype_prod_eq_prod
        (fun a u => Complex.exp (↑(inner ℝ u (x a * t)) * Complex.I))
    _ = _ := by
      simp [charFun_gaussianReal, ← Complex.exp_sum,
        Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, Finset.sum_mul,
        Finset.sum_div]

theorem map_draw_eval (i : I) :
    (std X.Col).map (X.draw · i) = gaussianReal 0 (X.var i).toNNReal :=
  map_dot _

theorem memLp_eval (i : I) (p : NNReal) :
    MemLp (X.draw · i) (↑p) (std X.Col) :=
  MemLp.comp_of_map (f := fun x => X.draw x i) (g := id) (by rw [map_draw_eval]; exact memLp_id_gaussianReal _)
    (Continuous.aemeasurable (by fun_prop))

/-- Anchor at one index. -/
abbrev anchor (i : I) : GaussianRows I where
  Col := X.Col
  row j a := X.row j a - X.row i a

theorem draw_anchor (i : I) (g : X.Col → ℝ) :
    (X.anchor i).draw g = fun j => X.draw g j - X.draw g i := by
  ext j
  simp [draw, anchor, sub_mul, Finset.sum_sub_distrib]

def gram (i j : I) : ℝ := ∑ a, X.row i a * X.row j a

theorem gram_anchor (i j k : I) :
    (X.anchor i).gram j k = (X.inc j i + X.inc k i - X.inc j k) / 2 := by
  rw [inc, inc, inc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  unfold anchor gram
  exact Finset.sum_congr rfl fun _ _ => by dsimp; ring

section
variable [Fintype I]

private theorem map_test (v : I → ℝ) :
    ((std X.Col).map X.draw).map (fun x => ∑ i, v i * x i) =
      gaussianReal 0 (∑ i, ∑ j, v i * v j * X.gram i j).toNNReal := by
  rw [Measure.map_map (Continuous.measurable (by fun_prop)) X.continuous_draw.measurable]
  have h : ((fun x => ∑ i, v i * x i) ∘ X.draw) =
      fun g => ∑ a, (∑ i, v i * X.row i a) * g a := by
    ext
    simp only [Function.comp_apply, draw, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [h, map_dot]
  congr 2
  simp only [sq, gram, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem map_draw_congr (h : X.gram = Y.gram) :
    (std X.Col).map X.draw = (std Y.Col).map Y.draw := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL : (⇑L) = fun x => ∑ i, L (Pi.single i 1) * x i := by
    ext x
    have hv : ∑ i, x i • Pi.single i (1 : ℝ) = x := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using (congrArg L hv).symm
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hL, map_test,
    map_test, h]

end

theorem memLp_draw [Fintype I] (p : NNReal) :
    MemLp X.draw (↑p) (std X.Col) :=
  memLp_pi_iff.mpr fun i => X.memLp_eval i p

theorem integrable_draw [Fintype I] : Integrable X.draw (std X.Col) :=
  (X.memLp_draw 1).integrable (by simp)

end OAI.NumberTheory.Langlands.GaussianRows
