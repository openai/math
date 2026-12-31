module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Supply
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Signed
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Contract.Cashier

/-! # The signed-moment conclusion -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Gram Filter MeasureTheory Contract

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a β : ℝ} {g T : Ω → Mat3} {h : Ω → ℝ}
    (p : Supply μ β g T h) (c : Calibrated a μ g T)

include p c

omit [IsFiniteMeasure μ] in
private lemma pick_terms {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, (0 : ℝ) < n ∧ (∀ σ w, Terms β σ n (T w) ε) ∧
      ∀ σ, Backed μ β g T h σ n := by
  have z : ∀ᶠ n in atTop, ∀ σ, ∀ t ∈ Set.range T, Terms β σ n t ε :=
    eventually_all.mpr fun σ => c.finite_T.eventually_all.mpr fun _ _ =>
      eventually_terms β σ _ he
  obtain ⟨n,hn,ht,hp⟩ := ((eventually_gt_atTop 0).and (z.and p)).exists
  exact ⟨n,by exact_mod_cast hn,fun σ w => ht σ _ (Set.mem_range_self w),hp⟩

variable [ReactorAPI] (i : Integrable h μ) (hn : ∀ᵐ w ∂μ, 0 ≤ h w)

include i hn

private lemma first :
    MemLp h 2 μ ∧ ∫ w, h w ∂μ = a := by
  obtain ⟨n,hy,t,b⟩ := pick_terms p c one_pos
  have f σ := wage_facts c (t σ) i hn (b σ)
  let r := (2*(n:ℝ))⁻¹
  have eq : h = fun w => r * (wage true n (g w) (T w) (h w) -
      wage false n (g w) (T w) (h w)) + (g w 0 * T w 0 - g w 0 * T w 1) := by
    funext w
    rw [wage_pair n _ _ _ (fun σ => zero_lt_one.trans_le (t σ w).bound),
      inv_mul_cancel_left₀ (by positivity : 2*(n:ℝ) ≠ 0)]
    ring
  have m j : MemLp (fun w => g w 0 * T w j) 2 μ :=
    (c.second_g 0).fun_mul (coeff_Lp c (fun t => t j))
  have mc := (m 0).sub (m 1)
  have w := ((f true).1.sub (f false).1).const_mul r
  rw [eq]
  refine ⟨w.add mc,?_⟩
  have z : (1 : ENNReal) ≤ 2 := by norm_num
  erw [integral_add (w.integrable z) (mc.integrable z),integral_const_mul,
    integral_sub ((f true).1.integrable z) ((f false).1.integrable z),
    integral_sub ((m 0).integrable z) ((m 1).integrable z),
    c.covar,c.covar,(f true).2,(f false).2]
  simp

open Topology in
theorem Supply.signed : Gram.Signed a β μ g T h := by
  obtain ⟨lp,e⟩ := first p c i hn
  refine ⟨lp,e,?_⟩
  have q : Integrable (fun w => h w ^ 2) μ := by
    simp only [pow_two]
    exact lp.integrable_mul lp
  let d := ∫ w, h w ^ 2 ∂μ
  have v : Tendsto (fun ε : ℝ => d - ε * d) (𝓝[>] 0) (𝓝 d) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (tendsto_const_nhds (x := d)).sub
      ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const d)
  apply le_of_tendsto v
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨n,-,t,b⟩ := pick_terms p c he
  have adj σ : Integrable (fun w => adjusted β σ n (g w) (T w) (h w)) μ ∧
      -(ε*d) ≤ ∫ w, adjusted β σ n (g w) (T w) (h w) ∂μ := by
    obtain ⟨l,k⟩ := excess_facts c (t σ) i hn (b σ)
    have r : Integrable (fun w => err β σ n (T w) * h w ^ 2) μ :=
      memLp_one_iff_integrable.mp ((coeff_Lp c _).fun_mul (memLp_one_iff_integrable.mpr q))
    have j := integral_mono r (q.const_mul ε)
      (fun w => mul_le_mul_of_nonneg_right (t σ w).small (sq_nonneg _))
    refine ⟨l.sub r,?_⟩
    rw [integral_const_mul] at j
    unfold d adjusted
    rw [integral_sub l r]
    linarith
  simp_rw [fun w => adjusted_pair β n (g w) (T w) (h w)
    (fun σ => zero_lt_one.trans_le (t σ w).bound)]
  erw [integral_add q (((adj true).1.add (adj false).1).div_const 2),
    integral_div,integral_add (adj true).1 (adj false).1]
  unfold d at *
  linarith [(adj true).2,(adj false).2]

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
