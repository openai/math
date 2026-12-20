module

public import OAI.NumberTheory.ShaAV.Analytic.Representation

/-!
# Ring operations on analytic functions and series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

lemma HasSeries.neg (hf : w.HasSeries r f F) :
    w.HasSeries r (fun x => -f x) (-F) := by
  simpa using (w.hasSeries_zero r).sub hf

lemma HasSeries.add (hf : w.HasSeries r f F) (hg : w.HasSeries r g G) :
    w.HasSeries r (fun x => f x + g x) (F + G) := by
  simpa using hf.sub hg.neg

lemma limit_coeff_truncPoly (w : World) (F : MvPowerSeries ι ℂ) (d : ι →₀ ℕ) :
    w.Limit atTop (fun t => coeff d (truncPoly t F : MvPowerSeries ι ℂ)) (coeff d F) :=
  limit_const.congr ((eventually_finset_mem_atTop d).mono fun _ hd =>
    (coeff_truncPoly_of_mem F hd).symm)

lemma Converges.bound_trunc [Finite ι] (hF : w.Converges r F) (hs : ∀ i, s i < r i) :
    ∃ B, ∀ᶠ t in atTop, ∀ x ∈ w.cdisc s, w.v ((truncPoly t F).eval x) ≤ B := by
  obtain ⟨B, hB⟩ := hF.analytic.bounded hs
  exact ⟨B + 1, (hF.hasSeries.eventually_trunc hs zero_lt_one).mono fun _ ht x hx =>
    v_le_of_approx (ht x hx) (hB x hx)⟩

/-- Multiplicativity of series expansions. -/
lemma HasSeries.mul [Finite ι] (hf : w.HasSeries r f F) (hg : w.HasSeries r g G) :
    w.HasSeries r (fun x => f x * g x) (F * G) := by
  classical
  refine hasSeries_of_smaller fun s _ hs => ?_
  obtain ⟨A, hA⟩ := hf.converges.bound_trunc hs
  obtain ⟨B, hB⟩ := hg.converges.bound_trunc hs
  refine hasSeries_of_limit (l := atTop) (B := A * B)
    (P := fun t => ↑(truncPoly t F * truncPoly t G)) ?_ ?_ ?_
  · filter_upwards [hA, hB] with t ha hb
    refine (w.hasSeries_poly s _).gauss fun x hx => ?_
    rw [map_mul, map_mul]
    have hx' := w.disc_subset_cdisc hx
    exact mul_le_mul (ha x hx') (hb x hx') (w.v.nonneg _)
      ((w.v.nonneg _).trans (ha x hx'))
  · intro d
    simp only [MvPolynomial.coe_mul, coeff_mul]
    exact limit_sum _ fun _ _ =>
      (w.limit_coeff_truncPoly F _).mul (w.limit_coeff_truncPoly G _)
  · intro x hx
    simp only [sum_poly, map_mul]
    have hx' := w.disc_mono (fun i => (hs i).le) hx
    exact (hf _ hx').limit.mul (hg _ hx').limit

lemma HasSeries.pow [Finite ι] (hf : w.HasSeries r f F) (n : ℕ) :
    w.HasSeries r (fun x => f x ^ n) (F ^ n) := by
  induction n with
  | zero => simpa using w.hasSeries_one r
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma Converges.neg (hf : w.Converges r F) :
    w.Converges r (-F) :=
  (hf.hasSeries.neg).converges

lemma Converges.sum_neg (hf : w.Converges r F)
    (hx : x ∈ w.disc r) :
    w.sum (-F) x = -w.sum F x :=
  (hf.hasSeries.neg).sum_eq hx

lemma Analytic.neg [Finite ι] (hf : w.Analytic r f) :
    w.Analytic r (fun x => -f x) :=
  (hf.hasSeries.neg).analytic

lemma Converges.add (hf : w.Converges r F) (hg : w.Converges r G) :
    w.Converges r (F + G) :=
  (hf.hasSeries.add hg.hasSeries).converges

lemma Converges.sum_add (hf : w.Converges r F) (hg : w.Converges r G)
    (hx : x ∈ w.disc r) :
    w.sum (F + G) x = w.sum F x + w.sum G x :=
  (hf.hasSeries.add hg.hasSeries).sum_eq hx

lemma Analytic.add [Finite ι] (hf : w.Analytic r f) (hg : w.Analytic r g) :
    w.Analytic r (fun x => f x + g x) :=
  (hf.hasSeries.add hg.hasSeries).analytic

lemma Converges.sub (hf : w.Converges r F) (hg : w.Converges r G) :
    w.Converges r (F - G) :=
  (hf.hasSeries.sub hg.hasSeries).converges

lemma Converges.sum_sub (hf : w.Converges r F) (hg : w.Converges r G)
    (hx : x ∈ w.disc r) :
    w.sum (F - G) x = w.sum F x - w.sum G x :=
  (hf.hasSeries.sub hg.hasSeries).sum_eq hx

lemma Analytic.sub [Finite ι] (hf : w.Analytic r f) (hg : w.Analytic r g) :
    w.Analytic r (fun x => f x - g x) :=
  (hf.hasSeries.sub hg.hasSeries).analytic

lemma Converges.mul [Finite ι] (hf : w.Converges r F) (hg : w.Converges r G) :
    w.Converges r (F * G) :=
  (hf.hasSeries.mul hg.hasSeries).converges

lemma Converges.sum_mul [Finite ι] (hf : w.Converges r F) (hg : w.Converges r G)
    (hx : x ∈ w.disc r) :
    w.sum (F * G) x = w.sum F x * w.sum G x :=
  (hf.hasSeries.mul hg.hasSeries).sum_eq hx

lemma Analytic.mul [Finite ι] (hf : w.Analytic r f) (hg : w.Analytic r g) :
    w.Analytic r (fun x => f x * g x) :=
  (hf.hasSeries.mul hg.hasSeries).analytic

lemma Converges.pow [Finite ι] (hf : w.Converges r F) (n : ℕ) :
    w.Converges r (F ^ n) :=
  (hf.hasSeries.pow n).converges

lemma Converges.sum_pow [Finite ι] (hf : w.Converges r F) (n : ℕ)
    (hx : x ∈ w.disc r) :
    w.sum (F ^ n) x = w.sum F x ^ n :=
  (hf.hasSeries.pow n).sum_eq hx

lemma Analytic.pow [Finite ι] (hf : w.Analytic r f) (n : ℕ) :
    w.Analytic r (fun x => f x ^ n) :=
  (hf.hasSeries.pow n).analytic

section
variable {A : ℝ}

lemma Gauss.neg (hf : w.Gauss r F A) : w.Gauss r (-F) A :=
  hf.converges.hasSeries.neg.gauss fun x hx => by rw [w.v.map_neg]; exact hf.bound x hx

lemma Gauss.add (hf : w.Gauss r F A) (hg : w.Gauss r G B) :
    w.Gauss r (F + G) (w.loss 2 * max A B) :=
  (hf.converges.hasSeries.add hg.converges.hasSeries).gauss fun x hx =>
    (w.v_add _ _).trans (mul_le_mul_of_nonneg_left
      (max_le_max (hf.bound x hx) (hg.bound x hx)) (by cases w <;> simp))

lemma Gauss.add' (hf : w.Gauss r F A) (hg : w.Gauss r G B) :
    w.Gauss r (F + G) (A + B) :=
  (hf.converges.hasSeries.add hg.converges.hasSeries).gauss fun x hx =>
    (w.v.add_le _ _).trans (add_le_add (hf.bound x hx) (hg.bound x hx))

lemma Gauss.sub (hf : w.Gauss r F A) (hg : w.Gauss r G B) :
    w.Gauss r (F - G) (w.loss 2 * max A B) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Gauss.sub' (hf : w.Gauss r F A) (hg : w.Gauss r G B) :
    w.Gauss r (F - G) (A + B) := by
  rw [sub_eq_add_neg]
  exact hf.add' hg.neg

lemma Gauss.mul [Finite ι] (hf : w.Gauss r F A) (hg : w.Gauss r G B) :
    w.Gauss r (F * G) (A * B) :=
  (hf.converges.hasSeries.mul hg.converges.hasSeries).gauss fun x hx => by
    rw [map_mul]
    exact mul_le_mul (hf.bound x hx) (hg.bound x hx) (w.v.nonneg _)
      (hf.nonneg (w.disc_pos hx))

lemma Gauss.pow [Finite ι] (hf : w.Gauss r F A) (n : ℕ) :
    w.Gauss r (F ^ n) (A ^ n) :=
  (hf.converges.hasSeries.pow n).gauss fun x hx => by
    rw [map_pow]
    exact pow_le_pow_left₀ (w.v.nonneg _) (hf.bound x hx) _

end

/-! ### Finite sums and products -/

variable {α : Type*} (w) {u : α → (ι → ℂ) → ℂ} {U : α → MvPowerSeries ι ℂ}

lemma hasSeries_sum (s : Finset α)
    (h : ∀ i ∈ s, w.HasSeries r (u i) (U i)) :
    w.HasSeries r (fun x => ∑ i ∈ s, u i x) (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w.hasSeries_zero r
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma converges_sum (s : Finset α) (h : ∀ i ∈ s, w.Converges r (U i)) :
    w.Converges r (∑ i ∈ s, U i) :=
  (w.hasSeries_sum s fun i hi => (h i hi).hasSeries).converges

lemma sum_sum (s : Finset α) (h : ∀ i ∈ s, w.Converges r (U i))
    (hx : x ∈ w.disc r) :
    w.sum (∑ i ∈ s, U i) x = ∑ i ∈ s, w.sum (U i) x :=
  (w.hasSeries_sum s fun i hi => (h i hi).hasSeries).sum_eq hx

lemma analytic_sum [Finite ι] (s : Finset α) (h : ∀ i ∈ s, w.Analytic r (u i)) :
    w.Analytic r (fun x => ∑ i ∈ s, u i x) :=
  (w.hasSeries_sum s fun i hi => (h i hi).hasSeries).analytic

lemma hasSeries_prod [Finite ι] (s : Finset α)
    (h : ∀ i ∈ s, w.HasSeries r (u i) (U i)) :
    w.HasSeries r (fun x => ∏ i ∈ s, u i x) (∏ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w.hasSeries_one r
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma converges_prod [Finite ι] (s : Finset α) (h : ∀ i ∈ s, w.Converges r (U i)) :
    w.Converges r (∏ i ∈ s, U i) :=
  (w.hasSeries_prod s fun i hi => (h i hi).hasSeries).converges

lemma sum_prod [Finite ι] (s : Finset α) (h : ∀ i ∈ s, w.Converges r (U i))
    (hx : x ∈ w.disc r) :
    w.sum (∏ i ∈ s, U i) x = ∏ i ∈ s, w.sum (U i) x :=
  (w.hasSeries_prod s fun i hi => (h i hi).hasSeries).sum_eq hx

lemma analytic_prod [Finite ι] (s : Finset α) (h : ∀ i ∈ s, w.Analytic r (u i)) :
    w.Analytic r (fun x => ∏ i ∈ s, u i x) :=
  (w.hasSeries_prod s fun i hi => (h i hi).hasSeries).analytic

lemma gauss_sum (s : Finset α) (hB : 0 ≤ B) (h : ∀ i ∈ s, w.Gauss r (U i) B) :
    w.Gauss r (∑ i ∈ s, U i) (w.loss s.card * B) :=
  (w.hasSeries_sum s fun i hi => (h i hi).converges.hasSeries).gauss fun x hx =>
    w.v_sum s _ hB fun i hi => (h i hi).bound x hx

lemma gauss_sum' {b : α → ℝ} (s : Finset α) (h : ∀ i ∈ s, w.Gauss r (U i) (b i)) :
    w.Gauss r (∑ i ∈ s, U i) (∑ i ∈ s, b i) :=
  (w.hasSeries_sum s fun i hi => (h i hi).converges.hasSeries).gauss fun x hx =>
    (w.triangle_sum s _).trans (Finset.sum_le_sum fun i hi => (h i hi).bound x hx)

lemma gauss_prod [Finite ι] {b : α → ℝ} (s : Finset α)
    (h : ∀ i ∈ s, w.Gauss r (U i) (b i)) :
    w.Gauss r (∏ i ∈ s, U i) (∏ i ∈ s, b i) :=
  (w.hasSeries_prod s fun i hi => (h i hi).converges.hasSeries).gauss fun x hx => by
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => w.v.nonneg _) fun i hi => (h i hi).bound x hx

end OAI.NumberTheory.RankCircuits.EC.World
