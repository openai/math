module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Voice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace VoiceScale
open Amp Finset
open scoped Classical

def mode (a : K) (x : Ade K) : ℂ := Ade.ψ (Ade.diag a * x)

@[fun_prop] lemma continuous_mode (a : K) : Continuous (mode a) := by unfold mode; fun_prop
@[simp] lemma norm_mode (a : K) (x) : ‖mode a x‖ = 1 := Ade.norm_ψ _
lemma periodic (a : K) : HoloPeriodic (mode a) := by
  intro b x
  rw [mode, mul_add, AddChar.map_add_eq_mul, ← map_mul Ade.diag, Ade.ψ_diag, one_mul]
  rfl

lemma mode_mean (a : K) : holoMean K (mode a) = if a = 0 then 1 else 0 := by
  rcases eq_or_ne a 0 with rfl|n
  · unfold mode; simp [holoMean_const]
  rw [ite_eq_right n]
  by_contra h
  apply n
  apply Ade.diag.injective
  rw [map_zero]
  apply Ade.zero_of_ψ
  intro x
  apply mul_right_cancel₀ h
  rw [one_mul]
  rw [← eval_left _ _ (continuous_mode _)]
  convert holoMean_shift (continuous_mode a) (periodic a) x using 2
  funext y
  simp [mode, mul_add, AddChar.map_add_eq_mul]

def coeff (a : K) (f : Ade K → ℂ) : ℂ :=
  holoMean K fun x => star (mode a x) * f x

lemma star_mode (a : K) (x) : star (mode a x) = Ade.ψ (-(Ade.diag a*x)) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (Ade.norm_ψ _)]
  rfl

lemma coeff_mode (a b : K) :
    coeff a (mode b) = if a = b then 1 else 0 := by
  have e (x) : star (mode a x)*mode b x = mode (b-a) x := by
    rw [star_mode, mode, mode, ← AddChar.map_add_eq_mul, map_sub, sub_mul]
    rw [neg_add_eq_sub]
  simp only [coeff, e, mode_mean, sub_eq_zero]
  rw [eq_comm (a := a)]

variable {I : Type*}
def wave (r : I → K) (c : I → ℂ) (s : Finset I) (x) :=
  ∑ i ∈ s, c i * mode (r i) x

@[fun_prop] lemma continuous_wave (r : I → K) (c) (s) : Continuous (wave r c s) := by
  unfold wave; fun_prop

lemma coeff_wave (a : K) (r : I → K) (c) (s) :
    coeff a (wave r c s) = ∑ i ∈ s, if a = r i then c i else 0 := by
  simp only [coeff, wave, mul_sum, mul_left_comm _ (c _)]
  rw [eval_sum _ s (F := fun i x => c i * (star (mode a x)*mode (r i) x)) (by intros; fun_prop)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [eval_left _ _ (by fun_prop)]
  change c i * coeff a (mode (r i)) = _
  rw [coeff_mode, mul_ite, mul_one, mul_zero]

private lemma mix {f : Ade K → ℂ} (hf : Continuous f) (r : I → K) (c) (s)
    (h : ∀ i ∈ s, coeff (r i) f = c i) :
    (holoMean K (fun x => star (wave r c s x)*f x)).re = ∑ i ∈ s, ‖c i‖^2 := by
  simp only [wave, star_sum, star_mul', sum_mul, mul_assoc]
  rw [eval_sum _ s (F := fun i x => star (c i) * (star (mode (r i) x)*f x)) (by intros; fun_prop), Complex.re_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [eval_left _ _ (by fun_prop)]
  change (star (c i) * coeff (r i) f).re = _
  rw [h i hi, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma cplx (a b : ℂ) (C : ℝ) (h : ‖b‖ ≤ C) :
    0 ≤ ((C^2 : ℝ) + star a * a - (star a*b + star a*b) : ℂ).re := by
  have u : (star a*b).re ≤ ‖a‖*C := (Complex.re_le_norm (star a*b)).trans (by
    rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
    Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Complex.star_def] at u
  linarith [sq_nonneg (‖a‖-C)]

lemma bessel {f : Ade K → ℂ} (hf : Continuous f) (C : ℝ) (b : ∀ x, ‖f x‖ ≤ C)
    {r : I → K} (inj : Function.Injective r) (s : Finset I) :
    ∑ i ∈ s, ‖coeff (r i) f‖^2 ≤ C^2 := by
  let c (i) := coeff (r i) f
  have n := (holoMean_spec K).nonneg (f := fun x =>
    (C^2 : ℝ) + star (wave r c s x)*wave r c s x -
      (star (wave r c s x)*f x + star (wave r c s x)*f x))
    (by fun_prop) (fun x => cplx _ _ _ (b x))
  rw [eval_sub _ (by fun_prop) (by fun_prop), eval_add _ (by fun_prop) (by fun_prop),
    eval_add _ (by fun_prop) (by fun_prop), holoMean_const,
    Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
    mix hf _ _ _ (by intros; rfl),
    mix (continuous_wave ..) _ _ _ (by intro i hi; simp [coeff_wave, inj.eq_iff, hi])] at n
  change ∑ i ∈ s, ‖c i‖^2 ≤ _
  linarith

lemma series {f : Ade K → ℂ} (hf : Continuous f) (pf : HoloPeriodic f)
    (r : I → K) (c : I → ℂ)
    (form : ∀ y, HasSum (fun i => c i * mode (r i) (Ade.send none y)) (f (Ade.send none y)))
    (a : K) :
    coeff a f = ∑' i, if a = r i then c i else 0 := by
  have sm : Summable c := by simpa [mode] using (form 0).summable
  let g (x) := ∑' i, c i * mode (r i) x
  have t : TendstoUniformly (wave r c) g atTop :=
    tendstoUniformly_tsum sm.norm (fun i x => by simp)
  have eq : g = f := by
    have cg := t.continuous (Eventually.of_forall (fun _ => continuous_wave ..)).frequently
    funext x
    refine (Ade.strong K).induction_on x (isClosed_eq cg hf) ?_
    rintro ⟨b, y⟩
    dsimp only [g]
    simp only [periodic _ _ _, pf b, (form y).tsum_eq]
  rw [eq] at t
  symm
  apply HasSum.tsum_eq
  change Tendsto (fun s => ∑ i ∈ s, _) atTop _
  simp_rw [← coeff_wave]
  rw [Metric.tendsto_nhds]
  obtain ⟨_, _, b⟩ := (holoMean_spec K).bound
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp t (ε/2) (half_pos hε)] with s hs
  rw [dist_comm, dist_eq_norm_sub, coeff, coeff, ← eval_sub _ (by fun_prop) (by fun_prop)]
  refine lt_of_le_of_lt (b.le (by fun_prop) (half_pos hε).le ?_) (by simpa)
  intro x _
  rw [← mul_sub, norm_mul, norm_star, norm_mode, one_mul, ← dist_eq_norm_sub]
  exact (hs x).le

lemma diagonal {f : GL2 (Ade K) → ℂ} (hf : Continuous f) (rf : LyricRoot f)
    (a : Kˣ) (x) :
    voice f (diagA (Ade.diagU a)*x) = coeff a.val (fun y => f (upper y * x)) := by
  simp only [voice_diagonal hf rf, coeff, star_mode]
