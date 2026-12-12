module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.Obstruction
public import OAI.NumberTheory.Transcendence.CurvePeriods.ComparisonPower
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Cost
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Slopes

/-!
# Gaps give no intermediate rate

Given a graded basis at critical slopes with a top gap, clip that
last slope (it saves a gap in total cost). Subtract the clipped slopes
from the archimedean weights, assigning rows to columns as in `row_match`.
Any vector has a top occupied slope, and its archimedean norm was
controlled on rows whose weight is reduced by at most that (clipped)
slope. We can therefore propagate **lower** bounds on heights to
these new systems. Then `obstruction_centered` applies. This is a
version of the Davenport step not requiring lattice rounding in a
triangular basis.

Composing with complementary compounds gives the Plücker conclusion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
open Arith Matrix Module Filter
open Real (exp log)
open Set (powersetCard)
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {n : Type} [Fintype n] [DecidableEq n] {c : Comparison K n}
  (i : RootI K)

variable (B : Betti S c)

lemma total_cost :
    (sys i B).cost ⊤ = ∑ v, v.val.weight * ∑ j, B.wt v j :=
  (B.system i).cost

lemma mass_pos (S : Marks K) : 0 < S.mass := by
  obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
  exact Finset.sum_pos (fun v _ ↦ v.val.weight_pos)
    ⟨S.inf w, Finset.mem_univ _⟩

section
open Finset

def iu : S → ℝ :=
  S.elim (fun _ ↦ 1) (fun _ ↦ 0)

private lemma iu_nonneg (v : S) : 0 ≤ iu v :=
  S.elim (motive := fun v ↦ 0 ≤ iu v) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) v

private lemma iu_sum : ∑ v : S, v.val.weight * iu v = 1 := by
  rw [S.sum]
  simp [iu, Place.sum_weight_inf]

variable (τ : n → ℝ) (f : S → ℝ) (e : S → Equiv.Perm n)

/-- Subtract clipped slopes at infinity; center. -/
def modified : Betti S c where
  r := B.r
  unit := B.unit
  wt v j := B.wt v j - (f v + iu v * τ (e v j))
  compat p v := by
    intro j l hjl
    refine B.compat p v ?_
    simpa [iu] using hjl

private lemma mod_local (v : S) :
    ∑ j, (modified B τ f e).wt v j =
      (∑ j, B.wt v j) - (f v * Fintype.card n + iu v * ∑ j, τ j) := by
  simp only [modified]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, Equiv.sum_comp (e v),
    sum_const, card_univ, nsmul_eq_mul, mul_comm (f v)]

private lemma mod_cost {g : ℝ} (hc : (sys i B).cost ⊤ = g + ∑ j, τ j) :
    (sys i (modified B τ f e)).cost ⊤ = g - Fintype.card n * ∑ v, v.val.weight * f v := by
  rw [total_cost]
  simp_rw [mod_local, mul_sub, mul_add, ← mul_assoc]
  rw [sum_sub_distrib, ← total_cost i, hc, sum_add_distrib, ← sum_mul, ← sum_mul, iu_sum]
  ring

private lemma choose_center [Nonempty n] {g : ℝ} (hg : 0 < g)
    (hc : (sys i B).cost ⊤ = g + ∑ j, τ j) :
    ∃ (f : S → ℝ) (κ : ℝ), 0 < κ ∧
      (0 < ∑ v, v.val.weight * f v) ∧
      ∀ e v, κ * Fintype.card n ≤ ∑ j, (modified B τ f e).wt v j := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨κ, hκ, hκg⟩ := exists_between (div_pos hg (mul_pos hn (mass_pos S)))
  rw [lt_div_iff₀ (mul_pos hn (mass_pos S)), ← mul_assoc] at hκg
  let f (v : S) :=
    ((∑ j, B.wt v j) - iu v * ∑ j, τ j) / Fintype.card n - κ
  have hf e v : ∑ j, (modified B τ f e).wt v j = κ * Fintype.card n := by
    rw [mod_local]
    dsimp only [f]
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    ring
  refine ⟨f, κ, hκ, ?_, fun e v ↦ (hf e v).ge⟩
  have he := mod_cost i B τ f (fun _ ↦ Equiv.refl _) hc
  rw [total_cost] at he
  simp_rw [hf] at he
  rw [← sum_mul, ← Marks.mass, mul_comm] at he
  have h := sub_pos.mpr (he ▸ hκg)
  rwa [sub_sub_cancel, mul_pos_iff_of_pos_left hn] at h

private lemma permute (t : ℝ) (ht : 0 ≤ t) (b : Basis n K (n → K)) :
    ∃ e, ∀ x : n → K, x ≠ 0 → ∀ a, (∀ j, b.repr x j ≠ 0 → τ j ≤ a) →
      (sys i B).ht t x ≤ (sys i (modified B τ f e)).ht t x +
        (S.mass * (Fintype.card n : ℝ) ^ Fintype.card n +
          ((∑ v, v.val.weight * f v) + a) * t) := by
  choose e he using fun v ↦ row_match b (obs i B v) (fun j ↦ Real.exp_pos (B.wt v j * t)) τ
  refine ⟨e, fun x hx a ha ↦ ?_⟩
  let C := (Fintype.card n : ℝ) ^ Fintype.card n
  let B' := modified B τ f e
  have heq : ∑ v : S, v.val.weight * (C + (f v + iu v * a) * t) =
      S.mass * C + ((∑ v, v.val.weight * f v) + a) * t := by
    simp_rw [mul_add, ← mul_assoc]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul]
    simp_rw [mul_add, ← mul_assoc]
    rw [sum_add_distrib, ← sum_mul, iu_sum, one_mul]
    rfl
  rw [← heq]
  apply TestSystem.ht_le_of_marked hx
  intro v
  let m := (loc i B' v).mag t x
  have hm : 0 < m := loc_pos i B' v t hx
  rw [Real.exp_add, mul_assoc]
  refine loc_le (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hm.le)) ?_
  refine he v x a ha _ (mul_nonneg (Real.exp_pos _).le hm.le) ?_
  intro j hj
  have hw : B.wt v j ≤ (f v + iu v * a) + B'.wt v j := by
    change _ ≤ _ + (B.wt v j - (f v + iu v * τ (e v j)))
    linear_combination mul_le_mul_of_nonneg_left hj (iu_nonneg v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (obs_le i B' v j x t) (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw ht))
    (norm_nonneg _)

end

variable {i B}

/-- A full slope budget with a unique top index is enough.
We express everything with *lower* bounds on heights of vectors
in terms of active basis coefficients. -/
lemma obstruction_graded [GeometryResults]
    (key : Key i c) {v : S} (hv : Allowed c v)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {b : ℕ → Basis n K (n → K)}
    {σ : n → ℝ}
    (lo : ∀ δ : ℝ, 0 < δ → ∀ᶠ s in atTop, ∀ x j, (b s).repr x j ≠ 0 →
      (σ j - δ) * t s ≤ (sys i B).ht (t s) x)
    (sum : (sys i B).cost ⊤ = ∑ j, σ j)
    {k : n} (top : ∀ j ≠ k, σ j < σ k)
    {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ s in atTop, NoBand (a * t s) (A * t s) (normal i B v (b s) k) := by
  have : Nonempty n := ⟨k⟩
  obtain ⟨g, hg, gap⟩ : ∃ g, 0 < g ∧ ∀ j ≠ k, σ j ≤ σ k - g := by
    have h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ≠ k, σ j ≤ σ k - r := by
      rw [eventually_all]
      intro j
      rw [eventually_all]
      intro hj
      simp_rw [le_sub_comm]
      exact (eventually_le_nhds (sub_pos.mpr (top j hj))).filter_mono nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin.and h).exists)
  let τ j := σ j - if j = k then g else 0
  have hc : (sys i B).cost ⊤ = g + ∑ j, τ j := by
    simp [sum, τ, Finset.sum_sub_distrib]
  have tk : τ k = σ k - g := by simp [τ]
  have tmax j : τ j ≤ τ k := by
    by_cases hj : j = k
    · rw [hj]
    · simpa [τ, hj] using gap j hj
  obtain ⟨f, κ, hκ, hd, hm⟩ := choose_center i B τ hg hc
  let d := ∑ v, v.val.weight * f v
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ε, hε, hεd, hεg⟩ :
      ∃ ε, 0 < ε ∧ Fintype.card n * ε < d ∧ Fintype.card n * ε < g := by
    simpa only [lt_div_iff₀' hn, lt_min_iff] using
      exists_between (div_pos (lt_min hd hg) hn)
  have obstruction := eventually_all.mpr fun e ↦ ht.eventually
    (obstruction_centered key hv hκ (hm e) (mod_cost i B τ f e hc)
      hε.le hεd hεg ha A)
  let C := S.mass * (Fintype.card n : ℝ) ^ Fintype.card n
  filter_upwards [ht.eventually (eventually_ge_atTop 0), lo _ (half_pos hε),
    ht.eventually (eventually_add_lt_slope (half_lt_self hε) C), obstruction] with
    s ht₀ hlow herr hobs
  obtain ⟨e, he⟩ := permute i B τ f (t s) ht₀ (b s)
  refine hobs e k (b s) ?_ ?_
  · intro x hx
    have hne : ((b s).repr x).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff _ (b s).repr.injective).mpr hx)
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ τ hne
    have high := he x hx (τ j) (fun l hl ↦ hmax l (Finsupp.mem_support_iff.mpr hl))
    have hjσ : τ j ≤ σ j := sub_le_self _ (by split <;> positivity)
    dsimp only [C] at herr
    linear_combination high + hlow x j (Finsupp.mem_support_iff.mp hj) + herr.le
      + mul_le_mul_of_nonneg_right hjσ ht₀
  · intro x hxk
    have hx : x ≠ 0 := by rintro rfl; simp at hxk
    have high := he x hx (τ k) (fun j _ ↦ tmax j)
    rw [tk] at high
    dsimp only [C] at herr
    linear_combination high + hlow x k hxk + herr.le

/-! ### Exterior systems -/

variable (i B)

def wedge (k : ℕ) : Betti S (c.compound k) where
  r v := (B.r v).compound k
  unit v := Matrix.compound_isUnit _ (B.unit v)
  wt v I := ∑ j ∈ I.val, B.wt v j
  compat p v := by
    rw [Comparison.mat_compound, ← Matrix.compound_map,
      ← Matrix.compound_inv k ((isUnit_iff_isUnit_det _).mp (B.unit_r_map _ ℂ)),
      ← Matrix.compound_transpose, ← Matrix.compound_mul, ← Matrix.compound_mul]
    intro I J hne
    by_contra hb
    refine hne (Matrix.compound_weight_eq ?_ I J hb)
    intro x y h
    exact of_not_not (fun h' ↦ h (B.compat p v h'))

variable (k : ℕ)

lemma wt_wedge (v : S) (I) :
    (wedge B k).wt v I = ∑ j ∈ I.val, B.wt v j := rfl

lemma test_wedge (v : S) :
    (wedge B k).test i v = (B.test i v).compound k := by
  induction v using S.elim with
  | arch v =>
    simp only [Betti.test_inf, Betti.chart, Matrix.compound_map, Comparison.mat_compound,
      wedge, Matrix.compound_mul, Matrix.compound_transpose]
  | nonarch p =>
    simp only [Betti.test_fin, Matrix.compound_map, wedge]

lemma sys_wedge :
    sys i (wedge B k) = ((B.system i).compound k).toTest := by
  apply congrArg BasisSystem.toTest
  simp only [Betti.system, BasisSystem.compound]
  congr 1
  exact funext (test_wedge i B k)

lemma eval_wedge (v : S) (b : Basis n K (n → K)) :
    (wedge B k).eval i v (basisMat (compoundBasis k b)) =
      (B.eval i v (basisMat b)).compound k := by
  rw [Betti.eval, basisMat_compoundBasis, test_wedge, ← Matrix.compound_map,
    ← Matrix.compound_mul]
  rfl

lemma obs_wedge (v : S) (b : Basis n K (n → K)) (I J : powersetCard n k) :
    obs i (wedge B k) v I (compoundBasis k b J) =
      (B.eval i v (basisMat b)).compound k I J := by
  rw [← eval_wedge]
  exact obs_col i _ v (basisMat (compoundBasis k b)) I J

variable {i B k}

omit [DecidableEq n] in
lemma Allowed.compound {v : S} (hv : Allowed c v) (k : ℕ) :
    Allowed (c.compound k) v :=
  Or.imp id (fun h ↦ by rw [h, Comparison.compound_one]) hv

lemma norm_sign {F : Type} [NormedField F] (u : ℤˣ) :
    ‖((u : ℤ) : F)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Complementary compounds. -/
lemma NoBand.jacobi {v : S} {b : Basis n K (n → K)}
    {l : ℕ} (h : l + k = Fintype.card n) {K₀ : powersetCard n k}
    {a A : ℝ} (hb : NoBand a A (normal i (wedge B k) v (compoundBasis k b) K₀)) :
    NoBand a A (fun I ↦ ‖obs i (wedge B l) v I (compoundBasis l b (powersetCard.compl h K₀))‖) := by
  have hu := (isUnit_iff_isUnit_det _).mp (B.unit_eval i v (basisMat_unit b))
  refine (hb.pullback (powersetCard.compl h).symm.surjective).scale
    (norm_nonneg (B.eval i v (basisMat b)).det) ?_
  intro I
  obtain ⟨J, rfl⟩ := (powersetCard.compl h).surjective I
  rw [Function.comp_apply, Equiv.symm_apply_apply, normal, eval_wedge,
    ← Matrix.compound_inv k hu, obs_wedge, ← Matrix.compound_inv_apply h hu, norm_mul, norm_mul]
  rw [norm_sign, one_mul]

open Finset in
private lemma separation_sum {s : n → ℝ} {d : ℝ} {I : powersetCard n k}
    (lo : ∀ j ∉ I.val, s j ≤ d) (hi : ∀ j ∈ I.val, d < s j) :
    ∀ J : powersetCard n k, J ≠ I → ∑ j ∈ J.val, s j < ∑ j ∈ I.val, s j := by
  intro J h
  obtain ⟨i, hiI, hiJ⟩ : ∃ i ∈ I.val, i ∉ J.val :=
    (powersetCard.exists_mem_notMem_iff_ne ..).mp h.symm
  have hh :
      (∑ j, if j ∈ J.val then s j - d else 0) <
        ∑ j, if j ∈ I.val then s j - d else 0 := by
    refine sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ _, ?_⟩
    · split_ifs with hm hm' hm'
      · exact le_rfl
      · exact sub_nonpos.mpr (lo _ hm')
      · exact sub_nonneg.mpr (hi _ hm').le
      · exact le_rfl
    · rw [ite_eq_right hiJ, ite_eq_left hiI]
      exact sub_pos.mpr (hi _ hiI)
  simpa [sum_ite_mem, sum_sub_distrib] using hh

/-! ### Evaluation along profiles -/

/-- Linear asymptotic along a sequence. -/
structure Rate (t f : ℕ → ℝ) (a : ℝ) : Prop where
  times : Tendsto t atTop atTop
  tendsto : Tendsto (fun s ↦ f s / t s) atTop (𝓝 a)

variable {t : ℕ → ℝ}

namespace Rate
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma pos (h : Rate t f a) : ∀ᶠ s in atTop, 0 < t s :=
  h.times.eventually (eventually_gt_atTop _)

lemma lower (h : Rate t f a) (hb : b < a) : ∀ᶠ s in atTop, b * t s < f s := by
  filter_upwards [h.pos, (tendsto_order.mp h.tendsto).1 _ hb] with s hs
  exact (lt_div_iff₀ hs).mp

lemma upper (h : Rate t f a) (hb : a < b) : ∀ᶠ s in atTop, f s < b * t s := by
  filter_upwards [h.pos, (tendsto_order.mp h.tendsto).2 _ hb] with s hs
  exact (div_lt_iff₀ hs).mp

lemma mono (h : Rate t f a) (h' : Rate t g b) (hle : ∀ᶠ s in atTop, f s ≤ g s) :
    a ≤ b := by
  apply le_of_tendsto_of_tendsto h.tendsto h'.tendsto
  filter_upwards [h.pos, hle] with s hs hfg
  exact div_le_div_of_nonneg_right hfg hs.le

lemma const (ht : Tendsto t atTop atTop) (C : ℝ) : Rate t (fun _ ↦ C) 0 :=
  ⟨ht, tendsto_const_nhds.div_atTop ht⟩

lemma slope (ht : Tendsto t atTop atTop) (a : ℝ) : Rate t (fun s ↦ a * t s) a := by
  refine ⟨ht, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with s hs
  exact (mul_div_cancel_right₀ a hs.ne').symm

lemma add (h : Rate t f a) (h' : Rate t g b) : Rate t (fun s ↦ f s + g s) (a + b) :=
  ⟨h.times, by simp_rw [add_div]; exact h.tendsto.add h'.tendsto⟩

lemma add_const (h : Rate t f a) (C : ℝ) : Rate t (fun s ↦ f s + C) a := by
  simpa only [add_zero] using h.add (const h.times C)

lemma sub_const (h : Rate t f a) (C : ℝ) : Rate t (fun s ↦ f s - C) a := by
  simp_rw [sub_eq_add_neg]
  exact h.add_const _

lemma sum {J : Type} (ht : Tendsto t atTop atTop)
    {s : Finset J} {f : J → ℕ → ℝ} {a : J → ℝ} (h : ∀ j ∈ s, Rate t (f j) (a j)) :
    Rate t (fun r ↦ ∑ j ∈ s, f j r) (∑ j ∈ s, a j) := by
  refine ⟨ht, ?_⟩
  simp_rw [Finset.sum_div]
  exact tendsto_finsetSum s (fun j hj ↦ (h j hj).tendsto)

lemma bounded_error (h : Rate t f a) (C : ℝ)
    (hg : ∀ᶠ s in atTop, f s - C ≤ g s ∧ g s ≤ f s + C) :
    Rate t g a := by
  refine ⟨h.times, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h.sub_const C).tendsto (h.add_const C).tendsto ?_ ?_⟩
  · filter_upwards [h.pos, hg] with s hs h
    exact div_le_div_of_nonneg_right h.1 hs.le
  · filter_upwards [h.pos, hg] with s hs h
    exact div_le_div_of_nonneg_right h.2 hs.le

lemma subseq (h : Rate t f a) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Rate (t ∘ φ) (f ∘ φ) a :=
  ⟨h.times.comp hφ.tendsto_atTop, h.tendsto.comp hφ.tendsto_atTop⟩

end Rate

variable (i B t)

/-- A profile with accompanying bases. -/
structure Run (α : ℕ → ℝ) where
  profile : (sys i B).Profile t α
  e : n ≃ Fin (Fintype.card n)
  b : ℕ → Basis n K (n → K)
  minimizes (s) : (sys i B).Minimizes (t s) e (b s)

/-- Key hypothesis for the family. -/
def Keys (F : CmpFamily K) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (c : Comparison K n), F.mem c → Key i c

variable {i B t} {α : ℕ → ℝ} {F : CmpFamily K}

namespace Run

lemma nonempty [GeometryResults] (h : (sys i B).Profile t α) :
    Nonempty (Run i B t α) := by
  choose b hb using fun s ↦ GeometryResults.minimizing (sys i B) (t s) (Fintype.equivFin n)
  exact ⟨⟨h, _, b, hb⟩⟩

variable (r : Run i B t α)

def slope (j : n) := α (r.e j).val

lemma rate (j : n) :
    Rate t (fun s ↦ (sys i B).minimum (t s) (r.e j).val) (r.slope j) :=
  ⟨r.profile.times, r.profile.tendsto _ (r.e j).isLt⟩

lemma rate_basis (j : n) :
    Rate t (fun s ↦ (sys i B).ht (t s) (r.b s j)) (r.slope j) := by
  simp_rw [show ∀ s j, _ = _ from r.minimizes]
  exact rate r j

def pw (I : powersetCard n k) := ∑ j ∈ I.val, r.slope j

def pl (I : powersetCard n k) (s : ℕ) := compoundBasis k (r.b s) I

lemma pl_ne (I : powersetCard n k) (s : ℕ) : r.pl I s ≠ 0 :=
  (compoundBasis k _).ne_zero I

lemma sum_pw :
    (sys i (wedge B k)).cost ⊤ = ∑ I : powersetCard n k, r.pw I := by
  simp only [pw]
  rw [sys_wedge, BasisSystem.cost_compound, sum_sum_powersetCard]
  have he := r.profile.sum
  rw [ordinate_card _ r.e] at he
  unfold slope
  rw [he]

private lemma rate_pw (I : powersetCard n k) :
    Rate t (fun s ↦ ∑ j ∈ I.val, (sys i B).minimum (t s) (r.e j).val) (r.pw I) :=
  Rate.sum r.profile.times (fun j _ ↦ r.rate j)

variable [GeometryResults]

lemma rate_pl (I : powersetCard n k) :
    Rate t (fun s ↦ (sys i (wedge B k)).ht (t s) (r.pl I s)) (r.pw I) := by
  obtain ⟨C, hC⟩ := GeometryResults.wedge (B.system i) k
  rw [sys_wedge]
  refine (r.rate_pw I).bounded_error C ?_
  filter_upwards [(r.rate_pw I).pos] with s hs
  have h := hC (t s) hs.le _ _ (r.minimizes s)
  exact ⟨h.lower I _ (by simp [pl]), h.upper I⟩

private lemma lo (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ s in atTop, ∀ x I, (compoundBasis k (r.b s)).repr x I ≠ 0 →
      (r.pw I - δ) * t s ≤ (sys i (wedge B k)).ht (t s) x := by
  obtain ⟨C, hC⟩ := GeometryResults.wedge (B.system i) k
  rw [sys_wedge]
  filter_upwards [r.profile.times.eventually (eventually_ge_atTop 0),
    eventually_all.mpr (fun I : powersetCard n k ↦
      ((r.rate_pw I).sub_const C).lower (sub_lt_self _ hδ))] with s hs hall x I hx
  exact (hall I).le.trans ((hC (t s) hs _ _ (r.minimizes s)).lower I x hx)

def Cut (I : powersetCard n k) : Prop :=
  ∃ d, (∀ j ∈ I.val, r.slope j ≤ d) ∧ (∀ j ∉ I.val, d < r.slope j)

/-- Plücker coordinate conclusion (paper's lem:plucker). Tilt at
a finite place is included if the comparison is trivial. -/
lemma noBand (key : Keys i F) (hc : F.mem c)
    {I : powersetCard n k} (cut : r.Cut I)
    {v : S} (hv : Allowed c v)
    {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ s in atTop, NoBand (a * t s) (A * t s)
      (fun J ↦ ‖obs i (wedge B k) v J (r.pl I s)‖) := by
  let l := Fintype.card n - k
  have h : k + l = Fintype.card n :=
    Nat.add_sub_of_le (I.property ▸ Finset.card_le_univ I.val)
  obtain ⟨K₀, rfl⟩ := (powersetCard.compl h).surjective I
  obtain ⟨d, hlo, hhi⟩ := cut
  have top : ∀ J ≠ K₀, r.pw J < r.pw K₀ := by
    refine separation_sum (d := d) (fun j hj ↦ hlo j (powersetCard.mem_compl.mpr hj)) ?_
    exact fun j hj ↦ hhi j (fun h' ↦ powersetCard.mem_compl.mp h' hj)
  filter_upwards [obstruction_graded (key _ _ (F.compound l hc)) (hv.compound l)
    r.profile.times r.lo r.sum_pw top ha A] with s hs
  exact hs.jacobi h

end Run

/-! ### Convergence criterion -/

lemma rate_minimum [GeometryResults] (h : (sys i B).Profile t α) (hk : k ≤ Fintype.card n) :
    Rate t (fun s ↦ (sys i (wedge B k)).minimum (t s) 0) (ordinate α k) := by
  have hh : Rate t (fun s ↦ ordinate ((sys i B).minimum (t s)) k) (ordinate α k) :=
    Rate.sum h.times (fun j hj ↦
      ⟨h.times, h.tendsto j ((Finset.mem_range.mp hj).trans_le hk)⟩)
  obtain ⟨C, hC⟩ := GeometryResults.wedge_min (B.system i) k hk
  rw [sys_wedge]
  apply hh.bounded_error C
  filter_upwards [hh.pos] with s hs
  have hbound := abs_le.mp (hC (t s) hs.le)
  rw [sub_le_iff_le_add', neg_le_sub_iff_le_add, ← sub_le_iff_le_add] at hbound
  exact hbound

lemma convergence_of_cut [GeometryResults]
    (h : ∀ t α (r : Run i B t α) k (I : powersetCard n k),
      r.Cut I → ∀ u β, Rate u (fun s ↦ (sys i (wedge B k)).minimum (u s) 0) β →
        β ≤ r.pw I) :
    (sys i B).Converges := by
  by_contra hn
  obtain ⟨t, u, α, β, k, ht, hu, -, hk, hgap, hlt⟩ := GeometryResults.divergence _ hn
  obtain ⟨r⟩ := Run.nonempty ht
  let I : powersetCard n k := ⟨initialFinset r.e k, card_initialFinset r.e hk.le⟩
  have cut : r.Cut I := by
    refine ⟨α (k - 1), ?_, ?_⟩
    · intro j hj
      have hltj := mem_initialFinset.mp hj
      exact ht.mono (r.e j).isLt ((Nat.sub_le k 1).trans_lt hk) (by omega)
    · intro j hj
      have hj' := not_lt.mp (mt mem_initialFinset.mpr hj)
      exact hgap.trans_le (ht.mono hk (r.e j).isLt hj')
  exact hlt.not_ge ((h t α r k I cut u _ (rate_minimum hu hk.le)).trans_eq
    (sum_initialFinset r.e α hk.le))

end OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
