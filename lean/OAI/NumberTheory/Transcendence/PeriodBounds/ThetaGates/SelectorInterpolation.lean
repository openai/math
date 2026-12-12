module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PatchGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper

/-!
# Selector interpolation

Instead of gluing after summing, extend each term after multiplication
by the shell. Maximum principle avoids estimates near singularities.
-/

@[expose] public section
noncomputable section

open Metric Set Filter
open scoped Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

/-- Divide entire functions (simple vanished zeros). -/
def button (f g : ℂ → ℂ) (z : ℂ) :=
  if g z = 0 then deriv f z / deriv g z else f z / g z

lemma button_mul (f g) (h : ∀ z, g z = 0 → f z = 0) (z) :
    button f g z * g z = f z := by
  by_cases hz : g z = 0
  · simp [hz,h z hz]
  · rw [button, ite_eq_right hz,div_mul_cancel₀ _ hz]

lemma button_entire {f g} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z, g z = 0 → f z = 0) (d : ∀ z, g z = 0 → deriv g z ≠ 0) :
    Differentiable ℂ (button f g) := by
  intro z
  by_cases hz : g z = 0
  · have slope' {a : ℂ → ℂ} (ha : Differentiable ℂ a) : DifferentiableAt ℂ (dslope a z) z :=
      ((Complex.differentiableOn_dslope univ_mem).mpr ha.differentiableOn).differentiableAt univ_mem
    have dg : dslope g z z ≠ 0 := by rw [dslope_same]; exact d z hz
    refine ((slope' hf).div (slope' hg) dg).congr_of_eventuallyEq ?_
    filter_upwards [(slope' hg).continuousAt.eventually_ne dg] with w e
    by_cases ww : w = z
    · simp [ww,button,hz]
    apply (eq_div_iff e).mpr
    rw [dslope_of_ne _ ww,dslope_of_ne _ ww,slope_def_field,slope_def_field,
      hz, h z hz,sub_zero,sub_zero, ← mul_div_assoc, button_mul _ _ h]
  · refine ((hf z).div (hg z) hz).congr_of_eventuallyEq ?_
    filter_upwards [(hg z).continuousAt.eventually_ne hz] with w hw
    simp [button,hw]

namespace InterpolatedSelector

open Real

local notation "I" => Complex.I

lemma cot (z) : Complex.cot (π * z) = I * ((e z + 1) / (e z - 1)) := by
  rw [Complex.cot_pi_eq_exp_ratio, div_mul_eq_div_div_swap, ← e,
    ← neg_sub (e z) 1, div_neg, div_eq_mul_inv _ I, Complex.inv_I]
  ring

lemma slope_e (z) : HasDerivAt e (2 * π * I * e z) z := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex_deriv z

lemma e_one_iff (z) : e z = 1 ↔ ∃ m : ℤ, z = m := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex_eq_one

lemma cot_radius (ε : ℝ) (hε : 0 < ε) :
    ∃ r, 0 < r ∧ ball 1 r ⊆ e '' ball 0 ε := by
  have hz : deriv e 0 ≠ 0 := by rw [(slope_e _).deriv]; simp [e_zero,pi_ne_zero]
  apply Metric.mem_nhds_iff.mp
  rw [← e_zero, ← (e_analytic 0).hasStrictDerivAt.map_nhds_eq hz]
  exact image_mem_map (ball_mem_nhds _ hε)

lemma shell_per (τ) (m : ℤ) : Function.Periodic (shell τ) m := by
  simpa using (shell_period τ).int_mul m

lemma shell_der (τ z) (m : ℤ) : deriv (shell τ) (z+m) = deriv (shell τ) z := by
  rw [← deriv_comp_add_const, funext (shell_per τ m)]

lemma period (τ z t) (m : ℤ) : whistle τ z (t+m) = whistle τ z t := by
  rw [whistle,whistle,shell_der,cot,cot, ← sub_sub,e_sub _ (m : ℂ),e_int,div_one]

lemma cot_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ D, 0 ≤ D ∧ ∀ z : ℂ, (∀ m : ℤ, ε ≤ dist z m) → ‖Complex.cot (π * z)‖ ≤ D := by
  obtain ⟨r,hr,h⟩ := cot_radius ε hε
  refine ⟨1 + 2/r, by positivity, fun z hz => ?_⟩
  have gap : r ≤ ‖e z - 1‖ := by
    by_contra! c
    rw [← dist_eq_norm] at c
    obtain ⟨w,d,b⟩ := h (mem_ball.mpr c)
    obtain ⟨m,hm⟩ := (e_one_iff (z-w)).mp (by rw [e_sub,b,div_self (e_ne _)])
    exact (hz m).not_gt (by rw [← hm,dist_eq_norm, sub_sub_cancel]; simpa using d)
  rw [cot,norm_mul,Complex.norm_I,one_mul,norm_div]
  calc
    _ ≤ (‖e z - 1‖ + 2) / ‖e z - 1‖ := by
      gcongr
      simpa [show e z - 1 + 2 = e z + 1 by ring] using norm_add_le (e z - 1) 2
    _ ≤ _ := by rw [add_div,div_self (hr.trans_le gap).ne']; gcongr

lemma apart {τ a z} (hz : z ∉ seed τ a) (n) :
    Complex.sin (π * (z - stalk τ a n)) ≠ 0 := by
  rw [Ne,Complex.sin_eq_zero_iff]
  rintro ⟨m,h⟩
  rw [mul_comm (m:ℂ),mul_right_inj' (Complex.ofReal_ne_zero.mpr pi_ne_zero), sub_eq_iff_eq_add'] at h
  exact hz ((seed_labels ..).mpr ⟨n,m,h⟩)

/-! ## Single stalk -/

def post (t z : ℂ) : ℂ := e (z - t) - 1

lemma post_zero (t z) : post t z = 0 ↔ ∃ m : ℤ, z = t + m := by
  rw [post,sub_eq_zero,e_one_iff]
  simp only [sub_eq_iff_eq_add']

lemma post_der (t z) : HasDerivAt (post t) (2 * π * I * e (z-t)) z :=
  ((slope_e _).comp_sub_const z t).sub_const 1

def tone (τ : ℍ) (t z : ℂ) : ℂ :=
  π * I * (e (z-t) + 1) * button (shell τ) (post t) z / deriv (shell τ) t

lemma tone_regular {τ t} (ht : t ∈ seeds τ) : Differentiable ℂ (tone τ t) := by
  have d := button_entire (shell_entire τ) (fun z => (post_der t z).differentiableAt)
    (fun z hz => by
      obtain ⟨m,rfl⟩ := (post_zero ..).mp hz
      rw [shell_per τ m, shell_zero]
      exact ht)
    (fun z _ => by rw [(post_der _ _).deriv]; simp [pi_ne_zero,e_ne])
  have : Differentiable ℂ e := fun z => (slope_e z).differentiableAt
  unfold tone
  fun_prop

lemma tone_off (τ) {t z} (h : post t z ≠ 0) :
    tone τ t z = shell τ z * whistle τ z t := by
  rw [tone, button, ite_eq_right h,whistle,cot,post]
  ring

lemma tone_on {τ t} (ht : t ∈ seeds τ) (m : ℤ) : tone τ t (t+m) = 1 := by
  rw [tone,button,ite_eq_left ((post_zero ..).mpr ⟨m,rfl⟩), (post_der _ _).deriv,shell_der,
    add_sub_cancel_left,e_int]
  have := shell_simple ht
  have : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  norm_num

lemma stalk_seed (τ a n) : stalk τ a n ∈ seeds τ := seed_sub τ a (stalk_mem ..)

lemma tone_whistle {τ a z} (hz : z ∉ seed τ a) (n) :
    tone τ (stalk τ a n) z = shell τ z * whistle τ z (stalk τ a n) :=
  tone_off τ (fun h => hz ((seed_labels ..).mpr ⟨n,(post_zero ..).mp h⟩))

/-! ## Whole interpolation -/

def tune (τ : ℍ) (a : Cell) (z : ℂ) := ∑' n, tone τ (stalk τ a n) z

lemma tune_off {τ a z} (hz : z ∉ seed τ a) :
    tune τ a z = shell τ z * ∑' n, whistle τ z (stalk τ a n) := by
  simp only [tune,tone_whistle hz, tsum_mul_left]

lemma values (τ a b) {z} (hz : z ∈ seed τ b) : tune τ a z = if a = b then 1 else 0 := by
  have hs := (shell_zero ..).mpr (seed_sub τ b hz)
  rcases eq_or_ne a b with rfl|ne
  · obtain ⟨n,m,rfl⟩ := (seed_labels ..).mp hz
    rw [ite_eq_left rfl,tune,tsum_eq_single n, tone_on (stalk_seed ..)]
    intro k hk
    have p : post (stalk τ a k) (stalk τ a n + m) ≠ 0 := by
      intro h
      obtain ⟨j,e⟩ := (post_zero ..).mp h
      refine hk (stalk_rep (τ := τ) (a := a) (m := m-j) ?_)
      rw [Int.cast_sub, ← add_sub_assoc,e,add_sub_cancel_right]
    rw [tone_off τ p,hs,zero_mul]
  · rw [ite_eq_right ne,tune_off (fun h => ne (seed_unique h hz)),hs,zero_mul]

lemma bell {c : ℝ} (hc : c < 0) : Summable (fun n : ℤ => exp (c * (n:ℝ)^2)) := by
  have h := summable_exp_nat_mul_of_ge hc (f := fun n => (n:ℝ)^2) (by
    intro i
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) i)
  simpa [summable_int_iff_summable_nat_and_neg] using h

lemma spaced {τ C} (h : Calm τ C) (a) (n) :
    C⁻¹^2 * (n:ℤ)^2 ≤ (stalk τ a n).im^2 := by
  have q : C⁻¹ ≤ τ.im / 2 := by
    have r := h.ratio
    have := τ.im_pos
    have := h.pos
    field_simp at *
    linarith [two_le_pi]
  rw [stalk_im, ← mul_pow, sq_le_sq,abs_mul,abs_mul,abs_of_pos τ.im_pos, abs_of_pos (inv_pos.mpr h.pos)]
  have half : |(n:ℝ)| / 2 ≤ |((a true).toNat:ℝ)/2 + n| := by
    rw [div_le_iff₀' (by norm_num : (0:ℝ) < 2), ← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have p : |n| ≤ |((a true).toNat:ℤ) + 2*n| := by
      simp only [abs_eq_max_neg]
      cases a true <;> norm_num <;> omega
    rw [mul_add, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast p
  nlinarith [mul_le_mul_of_nonneg_right q (abs_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left half τ.im_pos.le]

lemma normal (C) (hc : 1 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ u, Summable u ∧ (∀ n, 0 ≤ u n) ∧
      ∀ τ, Calm τ C → ∀ a z, ε ≤ infDist z (seed τ a) →
        ∀ n, ‖whistle τ z (stalk τ a n)‖ ≤ u n := by
  obtain ⟨D,d,b⟩ := cot_bound ε hε
  have p : 0 < C⁻¹ := by positivity
  have s := bell (mul_neg_of_neg_of_pos (neg_lt_zero.mpr p) (pow_pos p 2))
  refine ⟨_, (s.mul_left (exp (3*C))).mul_left (π * D), fun _ => by positivity, ?_⟩
  intro τ h a z g n
  rw [whistle,norm_div,div_eq_mul_inv,norm_mul,Complex.norm_of_nonneg pi_pos.le]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (b _ ?_) pi_pos.le)
    ((h.decay (stalk_seed ..)).trans ?_) (by positivity) (by positivity)
  · intro m
    rw [dist_eq_norm, sub_sub, ← dist_eq_norm]
    exact g.trans (infDist_le_dist_of_mem ((seed_labels ..).mpr ⟨n,m,rfl⟩))
  · rw [mul_assoc (-C⁻¹)]
    gcongr ?_ * exp ?_
    exact mul_le_mul_of_nonpos_left (spaced h _ _) (neg_nonpos.mpr p.le)

lemma uniform (C) (hc : 1 ≤ C) :
    ∃ u, Summable u ∧ (∀ n, 0 ≤ u n) ∧ ∀ τ, Calm τ C → ∀ a n z,
      ‖tone τ (stalk τ a n) z‖ ≤ u n * exp (9 * (2*C) * cloth z) := by
  obtain ⟨u,s,p,g⟩ := normal C hc _ (pad_pos hc)
  refine ⟨u,s,p,fun τ h a n => h.remedy (by positivity) (p n)
    (tone_regular (stalk_seed ..)) ?_⟩
  intro z hz
  have d := hz.trans (infDist_le_infDist_of_subset (seed_sub τ a) (seed_ne τ a))
  have m := inf_pos.mpr ((pad_pos hc).trans_le hz)
  rw [tone_whistle (fun f => m (seed_sub τ a f)), norm_mul, mul_comm]
  exact mul_le_mul (g τ h a z d n) (h.both _ _ (.inr rfl)).2 (norm_nonneg _) (p n)

lemma select (C) (hc : 1 ≤ C) :
    ∃ D, 32 ≤ D ∧ ∀ τ, Calm τ C → ∀ a, Selector τ a (tune τ a) D := by
  obtain ⟨u,s,p,g⟩ := uniform C hc
  let A := ∑' n, u n
  refine ⟨max 32 (A + 9 * (2*C)),le_max_left ..,fun τ h a =>
    ⟨?_,values τ a,fun z => ?_⟩⟩
  · intro z
    refine (Complex.differentiableOn_tsum_of_summable_norm
      (s.mul_right (exp (9 * (2*C) * (9*cloth z))))
      (fun n => (tone_regular (stalk_seed τ a n)).differentiableOn)
      isOpen_ball ?_).differentiableAt (ball_mem_nhds z (by norm_num : (0:ℝ)<2))
    intro n w hw
    apply (g τ h a n w).trans
    have := p n
    gcongr
    exact cloth_near (mem_ball.mp hw).le
  · apply le_trans (tsum_of_norm_bounded (s.hasSum.mul_right _) (fun n => g τ h a n z))
    have a0 : 0 ≤ A := tsum_nonneg p
    calc
      _ ≤ exp (A * cloth z) * exp (9 * (2*C) * cloth z) := by
        gcongr
        change A ≤ _
        nlinarith [add_one_le_exp (A * cloth z), cloth_one z]
      _ ≤ _ := by
        rw [← exp_add,← add_mul]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) (cloth_pos z).le)

end InterpolatedSelector

lemma buttons : Buttons where
  closed := seeds_closed
  cells := seeds_iff
  closed_seed := seed_closed
  distinct := seed_unique
  root_mem := root_mem
  labels := seed_labels
  stalk_mem := stalk_mem
  stalk_rep := stalk_rep
  shell_entire := shell_entire
  shell_period := shell_period
  shell_zero := shell_zero
  shell_simple := shell_simple
  whistle_period := InterpolatedSelector.period
  explicit _ hK := by
    obtain ⟨C,hc,h⟩ := calm hK
    obtain ⟨D,d,s⟩ := InterpolatedSelector.select C hc
    refine ⟨D,d,fun τ hτ a => ⟨_,s τ (h τ hτ) a,
      fun z hz => ⟨InterpolatedSelector.apart hz,?_,InterpolatedSelector.tune_off hz⟩⟩⟩
    obtain ⟨_,sm,_,g⟩ := InterpolatedSelector.normal C hc _
      (((seed_closed τ a).notMem_iff_infDist_pos (seed_ne τ a)).mp hz)
    exact sm.of_norm_bounded (g τ (h τ hτ) a z le_rfl)
  decay _ hK := by
    obtain ⟨C,hc,h⟩ := calm hK
    exact ⟨_,C⁻¹,Real.exp_pos _,by positivity,fun τ hτ _ => (h τ hτ).decay⟩
  normal _ hK ε he := by
    obtain ⟨C,hc,h⟩ := calm hK
    obtain ⟨_,sm,_,g⟩ := InterpolatedSelector.normal C hc ε he
    exact ⟨_,sm,fun τ hτ => g τ (h τ hτ)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
