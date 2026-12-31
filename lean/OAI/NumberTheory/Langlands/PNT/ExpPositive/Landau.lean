module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# A Landau-type lemma by absolute monotonicity

A pointwise limit on the real interval `(-∞,1)` of functions built
from positive-exponent exponentials using `+`, `*`, and nonnegative
constants is absolutely monotone. If it is nonzero at zero and extends to
an entire function, the extension does not vanish anywhere to the right
on the real line.

We realize the necessary positivity by testing against finite linear
combinations of evaluations.
-/

public section

namespace OAI.NumberTheory.Langlands.PNT

open Filter Topology
open scoped ComplexOrder

@[expose] def ExpPositive (f : ℝ → ℂ) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (x : ι → ℝ) (c : ι → ℂ)
    (_ : ∀ i, x i < 1) (_ : ∀ u : ℝ, 0 ≤ u → 0 ≤ ∑ i, c i * Real.exp (u * x i)),
    0 ≤ ∑ i, c i * f (x i)

namespace ExpPositive

variable {f g : ℝ → ℂ} {α : Type*}

theorem nonneg (hf : ExpPositive f) {x} (hx : x < 1) : 0 ≤ f x := by
  simpa using hf (fun _ : Unit => x) (fun _ => 1) (fun _ => hx)
    (fun u _ => by simpa only [one_mul, Fintype.sum_unique] using
      (show (0:ℂ) ≤ ↑(Real.exp (u*x)) from Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le,rfl⟩))

theorem congr (hf : ExpPositive f) (h : ∀ x, x < 1 → f x = g x) : ExpPositive g := by
  intro ι _ x c hx hc
  simp only [← fun i => h _ (hx i)]
  exact hf x c hx hc

theorem exp {u : ℝ} (hu : 0 ≤ u) : ExpPositive (fun x => Real.exp (u*x)) :=
  by intro _ _ _ _ _ h; exact h u hu

theorem one : ExpPositive (fun _ => 1) := (exp le_rfl).congr (fun _ _ => by simp)

theorem const {z : ℂ} (hz : 0 ≤ z) : ExpPositive (fun _ => z) := by
  intro ι _ x c hx hc
  rw [← Finset.sum_mul]
  exact mul_nonneg (by simpa using hc 0 le_rfl) hz

theorem add (hf : ExpPositive f) (hg : ExpPositive g) :
    ExpPositive (fun x => f x + g x) := by
  intro ι _ x c hx hc
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_nonneg (hf x c hx hc) (hg x c hx hc)

theorem mul (hf : ExpPositive f) (hg : ExpPositive g) :
    ExpPositive (fun x => f x * g x) := by
  intro ι _ x c hx hc
  simp_rw [← mul_assoc]
  apply hg x _ hx
  intro u hu
  simp_rw [mul_right_comm _ (f _)]
  apply hf x _ hx
  intro v hv
  simp_rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← add_mul]
  exact hc _ (add_nonneg hu hv)

theorem pow (hf : ExpPositive f) (n : ℕ) : ExpPositive (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

variable {F : α → ℝ → ℂ}

theorem limits (hF : ∀ i, ExpPositive (F i)) {l : Filter α} [l.NeBot]
    (h : ∀ x, x < 1 → Tendsto (F · x) l (𝓝 (f x))) :
    ExpPositive f := by
  intro ι _ x c hx hc
  exact ge_of_tendsto' (tendsto_finsetSum _ fun i _ => (h _ (hx i)).const_mul _)
    (fun i => hF i x c hx hc)

theorem hasSum (hF : ∀ i, ExpPositive (F i))
    (h : ∀ x, x < 1 → HasSum (F · x) (f x)) : ExpPositive f := by
  classical
  refine limits (F := fun s x => ∑ i ∈ s, F i x) ?_ h
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const le_rfl
  | insert i _ hi ih => simp only [Finset.sum_insert hi]; exact add (hF i) ih

theorem hasProd (hF : ∀ i, ExpPositive (F i))
    (h : ∀ x, x < 1 → HasProd (F · x) (f x)) : ExpPositive f := by
  classical
  refine limits (F := fun s x => ∏ i ∈ s, F i x) ?_ h
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | insert i _ hi ih => simp only [Finset.prod_insert hi]; exact mul (hF i) ih

theorem geom (hf : ExpPositive f) (h : ∀ x, x < 1 → ‖f x‖ < 1) :
    ExpPositive (fun x => (1 - f x)⁻¹) :=
  hasSum (fun n => hf.pow n) fun x hx => hasSum_geometric_of_norm_lt_one (h x hx)

theorem derivative (hf : ExpPositive f) (h : ∀ x, HasDerivAt f (g x) x) :
    ExpPositive g := by
  intro ι _ x c hx hc
  apply ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
    (h (x i)).tendsto_slope_zero_right.const_mul _)
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, x i + t < 1 :=
    eventually_all.mpr (fun i =>
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add tendsto_id)).eventually
        (gt_mem_nhds (by simpa using hx i)))
  filter_upwards [self_mem_nhdsWithin, small] with t (ht : 0 < t) hxt
  simp_rw [Complex.real_smul, mul_left_comm (c _), ← Finset.mul_sum]
  apply mul_nonneg (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr ht.le, rfl⟩)
  let y : ι ⊕ ι → ℝ := Sum.elim (fun i => x i + t) x
  let d : ι ⊕ ι → ℂ := Sum.elim c (-c)
  have eq (p : ℝ → ℂ) :
      ∑ i, d i * p (y i) = ∑ i, c i * (p (x i+t) - p (x i)) := by
    simp [d, y, Fintype.sum_sum_type, Finset.sum_add_distrib, sub_eq_add_neg, mul_add]
  rw [← eq]
  refine hf _ _ (Sum.rec hxt hx) ?_
  intro u hu
  rw [eq (fun z => Real.exp (u*z))]
  simp_rw [mul_add u, Real.exp_add, Complex.ofReal_mul]
  have id (a b : ℂ) : a*b - a = a*(b-1) := by ring
  simp_rw [id, ← mul_assoc, ← Finset.sum_mul]
  apply mul_nonneg (hc u hu)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hu ht.le)), rfl⟩

variable {F : ℂ → ℂ}

theorem taylor (hF : ExpPositive fun x => F x) (h : Differentiable ℂ F) (n : ℕ) :
    ExpPositive (fun x => iteratedDeriv n F x) := by
  induction n generalizing F with
  | zero => simpa
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact ih (hF.derivative fun x => (h x).hasDerivAt.comp_ofReal) h.deriv

theorem landau (hF : ExpPositive fun x => F x) (h : Differentiable ℂ F)
    {z : ℂ} (hz : 0 ≤ z) : F 0 ≤ F z := by
  have s := Complex.hasSum_taylorSeries_of_entire h 0 z
  simp only [sub_zero] at s
  have := le_hasSum s 0 (fun n _ => by
    have p : 0 ≤ iteratedDeriv n F 0 := by simpa using (hF.taylor h n).nonneg zero_lt_one
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (mul_nonneg (pow_nonneg hz n) p))
  simpa

theorem landau_ne (hF : ExpPositive fun x => F x) (h : Differentiable ℂ F)
    (hne : F 0 ≠ 0) {z : ℂ} (hz : 0 ≤ z) : F z ≠ 0 :=
  let p : 0 ≤ F 0 := by simpa using hF.nonneg zero_lt_one
  ((p.lt_of_ne hne.symm).trans_le (hF.landau h hz)).ne'


theorem geom_quad (hf : ExpPositive f) (h : ∀ x, x < 1 → ‖f x‖ < 1)
    {a : ℂ} (ha : a = 0 ∨ a = 1 ∨ a = -1) :
    ExpPositive (fun x => (1 - f x)⁻¹ * (1 - a * f x)⁻¹) := by
  have h' := hf.geom h
  rcases ha with rfl|rfl|rfl
  · simpa using h'
  · simp only [one_mul]; exact h'.mul h'
  · have p : ExpPositive fun x => (1 - f x ^ 2)⁻¹ :=
      (hf.pow 2).geom (fun x hx => by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (h x hx) (by decide))
    apply p.congr
    intro x _
    rw [← mul_inv]
    ring_nf

theorem factor_quad {q : ℕ} (hq : 1 < q) {a : ℂ} (ha : a = 0 ∨ a = 1 ∨ a = -1) :
    ExpPositive (fun x =>
      (1 - (q : ℂ)^(-(2 - (x : ℂ))))⁻¹ * (1 - a * (q : ℂ)^(-(2 - (x : ℂ))))⁻¹) := by
  have hr : 1 < (q : ℝ) := by exact_mod_cast hq
  have hℓ := Real.log_pos hr
  have hc : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have id (x : ℝ) : (q : ℂ)^(-(2 - (x : ℂ))) = Real.exp (Real.log q * (-(2 - x))) := by
    rw [Complex.cpow_def_of_ne_zero hc, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_log (by linarith)]
    push_cast; rfl
  simp_rw [id]
  refine geom_quad ?_ ?_ ha
  · have : (0:ℂ) ≤ Real.exp (Real.log q * (-2)) :=
      Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le, rfl⟩
    refine ((const this).mul (exp hℓ.le)).congr (fun x _ => ?_)
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  · intro x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hℓ (by linarith))

end ExpPositive
end OAI.NumberTheory.Langlands.PNT
