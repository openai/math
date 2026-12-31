module

public import OAI.NumberTheory.Langlands.LatticeModifications.Width.Difference
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!
# Seed for positive deconvolution

Constructed as the product of positive trigonometric polynomials at geometric
scales. A single active scale ensures decay.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Width

open MeasureTheory Filter Topology
open Real (exp cos)

structure Seed (ι : Type) [Fintype ι] where
  f : (ι → ℝ) → ℝ
  P : ℝ
  P_pos : 0 < P
  kernel : Kernel (fun u => P * ‖u‖) f
  mass : (∫ x, f x) = 1
  c : ℝ
  c_pos : 0 < c
  tail : Integrable (fun x => (1 + ‖x‖) * exp (c * √‖x‖) * f x)

end OAI.NumberTheory.Langlands.LatticeModifications.Width
end
end

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Width

open MeasureTheory Filter Topology
open Real (exp cos)

private def wave (x : ℝ) : ℂ := Complex.exp ((↑(x/4) : ℂ) * Complex.I)

private lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma wave_add (x u : ℝ) : wave (x+u) = wave u * wave x := by
  unfold wave
  rw [add_div, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]

private lemma wave_small (u : ℝ) : ‖wave u - 1‖ ≤ |u| := by
  by_cases hu : 2 ≤ |u|
  · exact (norm_sub_le ..).trans (by rw [wave_norm, norm_one]; norm_num; exact hu)
  have hz : ‖(↑(u/4) : ℂ) * Complex.I‖ = |u| / 4 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      Complex.norm_I, mul_one]; norm_num
  refine (Complex.norm_exp_sub_one_le (hz ▸ ?_)).trans (by rw [hz]; linarith [abs_nonneg u])
  linarith


private lemma wave_iter (l : List ℝ) (x : ℝ) (a : ℂ) :
    |iterDiff l (fun y => (a * wave y).re) x| ≤ ‖a‖ * tab abs l := by
  induction l generalizing a with
  | nil =>
    rw [iterDiff_nil, tab_nil, mul_one]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, wave_norm, mul_one]
  | cons u l ih =>
    have he : delta u (fun y => (a * wave y).re) = fun y => (a * (wave u - 1) * wave y).re := by
      ext y
      rw [delta, wave_add, mul_assoc _ (_ - _) _, sub_mul, one_mul, mul_sub,
        Complex.sub_re]
    rw [iterDiff_cons, he, tab_cons, ← mul_assoc]
    apply (ih _).trans
    rw [norm_mul]
    have hu : ‖wave u - 1‖ ≤ bill |u| :=
      (wave_small u).trans (le_mul_of_one_le_right (abs_nonneg u)
        (Real.one_le_exp (abs_nonneg u)))
    gcongr
    exact tab_nonneg abs_nonneg l

private def factor (x : ℝ) := (2 + cos (x/4))/3

private lemma factor_lower (x) : (1:ℝ)/3 ≤ factor x := by
  unfold factor
  linarith [Real.neg_one_le_cos (x/4)]

private lemma factor_nonneg (x) : 0 ≤ factor x := (by norm_num : (0:ℝ) ≤ 1/3).trans (factor_lower x)

private lemma delta_factor (u : ℝ) : delta u factor = fun y => 1/3 * ((wave u - 1) * wave y).re := by
  ext y
  have he (x) : (wave x).re = cos (x/4) := Complex.exp_ofReal_mul_I_re _
  rw [delta, sub_mul, ← wave_add, one_mul, Complex.sub_re, he, he]
  unfold factor; ring


private lemma factor_kernel : Kernel abs factor where
  price := abs_nonneg
  nonneg := factor_nonneg
  shift x u := by
    have h : ((wave u - 1) * wave x).re ≤ |u| := by
      apply (Complex.re_le_norm _).trans
      rw [norm_mul, wave_norm, mul_one]
      exact wave_small u
    calc
      _ = factor x + delta u factor x := by rw [delta, add_sub_cancel]
      _ ≤ (|u|+1)*factor x := by
        rw [delta_factor]
        nlinarith [factor_lower x, abs_nonneg u]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (factor_nonneg _)
  good := by
    refine ⟨zero_le_one, fun l x => ?_⟩
    cases l with
    | nil => rw [iterDiff_nil, tab_nil, one_mul, one_mul, abs_of_nonneg (factor_nonneg x)]
    | cons u l =>
      rw [iterDiff_cons, delta_factor, iterDiff_const_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/3),
        one_mul, tab_cons, mul_comm _ (factor x)]
      have hu : ‖wave u - 1‖ ≤ bill |u| :=
        (wave_small u).trans (le_mul_of_one_le_right (abs_nonneg u)
          (Real.one_le_exp (abs_nonneg u)))
      gcongr
      · exact factor_nonneg _
      · exact factor_lower x
      · exact (wave_iter ..).trans (mul_le_mul_of_nonneg_right hu (tab_nonneg abs_nonneg l))

private def term (j : ℕ) (x : ℝ) := factor (x/4^j)^((2:ℕ)^j)
private def partialProd (n : ℕ) (x : ℝ) := ∏ j ∈ Finset.range n, term j x


private lemma term_le (j x) : term j x ≤ 1 :=
  pow_le_one₀ (factor_nonneg _) (by unfold factor; linarith [Real.cos_le_one (x/4^j/4)])

private lemma partial_kernel (n) : Kernel (fun u => 2*|u|) (partialProd n) := by
  have h (j : ℕ) : Kernel (fun u => (1/2)^j * |u|) (term j) := by
    apply ((factor_kernel.comp (· / 4^j) (by intros; exact add_div ..)).pow (2^j)).mono
    intro u
    rw [Nat.cast_pow, Nat.cast_ofNat, abs_div, abs_of_pos (show (0:ℝ)<4^j by positivity),
      ← mul_div_assoc, mul_div_right_comm, ← div_pow]
    norm_num
  apply (Kernel.prod h _).mono
  intro u
  rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
  gcongr
  have : 0 ≤ ((1:ℝ)/2)^n := by positivity
  rw [div_le_iff_of_neg (by norm_num : (1:ℝ)/2 - 1 < 0) ]
  linarith

private lemma partial_anti (x) : Antitone (partialProd · x) := by
  refine antitone_nat_of_succ_le fun n => ?_
  simp only [partialProd, Finset.prod_range_succ]
  exact mul_le_of_le_one_right ((partial_kernel n).nonneg x) (term_le n x)

private lemma partial_bdd (x) : BddBelow (Set.range (partialProd · x)) :=
  ⟨0, by rintro _ ⟨n,rfl⟩; exact (partial_kernel n).nonneg x⟩

private lemma partial_one (n x) : partialProd n x ≤ 1 := by
  simpa [partialProd] using partial_anti x (Nat.zero_le n)

private def uni (x : ℝ) := ⨅ n, partialProd n x


private lemma uni_kernel : Kernel (fun u => 2*|u|) uni :=
  Kernel.of_tendsto partial_kernel fun x => tendsto_atTop_ciInf (partial_anti x) (partial_bdd x)

private lemma uni_one (x) : uni x ≤ 1 :=
  (ciInf_le (partial_bdd x) 0).trans (partial_one 0 x)

private lemma uni_zero : uni 0 = 1 := by
  have : factor 0 = 1 := by simp only [factor, zero_div, Real.cos_zero]; norm_num
  simp [uni, partialProd, term, this]

private lemma uni_term (x j) : uni x ≤ term j x := by
  apply (ciInf_le (partial_bdd x) (j+1)).trans
  simp only [partialProd, Finset.prod_range_succ]
  exact mul_le_of_le_one_left (pow_nonneg (factor_nonneg _) _) (partial_one j x)

private lemma uni_exp :
    ∃ b > 0, ∀ x : ℝ, uni x ≤ exp (-b * √|x| + b) := by
  let d := 1 - factor 1
  have hd : 0 < d := by
    have h : cos (1/4) < cos 0 := Real.strictAntiOn_cos
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨by norm_num, by linarith [Real.two_le_pi]⟩ (by norm_num)
    rw [Real.cos_zero] at h
    dsimp [d, factor]
    linarith

  refine ⟨d/2, by positivity, fun x => ?_⟩
  rcases le_total |x| 1 with hx|hx
  · have : √|x| ≤ 1 := by simpa using Real.sqrt_le_sqrt hx
    exact (uni_one x).trans (Real.one_le_exp (by nlinarith))
  obtain ⟨j, low, high⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<4)
  have lo := (one_le_div (show (0:ℝ) < 4^j by positivity)).mpr low
  have hi : |x|/4^j ≤ 4 :=
    (div_le_iff₀ (by positivity : (0:ℝ) < 4^j)).mpr ((pow_succ' (4:ℝ) j ▸ high).le)
  have fact : factor (x/4^j) ≤ factor 1 := by
    unfold factor; gcongr
    rw [←Real.cos_abs, abs_div, abs_div, abs_of_pos (show (0:ℝ)<4^j by positivity),
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    apply Real.strictAntiOn_cos.antitoneOn <;>
      (try constructor) <;> linarith [Real.two_le_pi]
  have fd : factor (x/4^j) ≤ exp (-d) := fact.trans
    (by unfold d; linarith [Real.add_one_le_exp (-(1-factor 1))])
  apply (uni_term x j).trans
  apply (pow_le_pow_left₀ (factor_nonneg _) fd _).trans
  rw [← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, Real.exp_le_exp]
  have hs : √|x| ≤ 2^(j+1) := by
    refine (Real.sqrt_le_iff ..).mpr ⟨by positivity, ?_⟩
    rw [← pow_right_comm]; norm_num; exact high.le
  rw [pow_succ] at hs
  nlinarith


variable {ι : Type} [Fintype ι]

private def box (x : ι → ℝ) := ∏ i, uni (x i)

private lemma box_kernel :
    Kernel (fun u => (2 * (Fintype.card ι+1:ℝ))*‖u‖) (box (ι := ι)) := by
  apply (Kernel.prod (fun i => uni_kernel.comp (fun x : ι → ℝ => x i) (by intros; rfl)) Finset.univ).mono
  intro u
  calc
    _ ≤ ∑ _i : ι, 2 * ‖u‖ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [norm_nonneg u]

private lemma box_cont : Continuous (box (ι := ι)) :=
  box_kernel.good.continuous box_kernel.price (by
    simpa only [mul_zero] using tendsto_norm_zero.const_mul _)


private lemma box_exp : ∃ b > 0, ∃ k : ℝ, ∀ x : ι → ℝ,
    box x ≤ exp (-b * √‖x‖ + k) := by
  obtain ⟨b,hb,bd⟩ := uni_exp
  refine ⟨b,hb,(Fintype.card ι)*b, fun x => ?_⟩
  apply (Finset.prod_le_prod₀ (fun _ _ => uni_kernel.nonneg _) (fun _ _ => bd _)).trans
  rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_le_exp]
  have hs : 0 ≤ ∑ i, √|x i| := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [neg_mul, neg_mul]; gcongr
  refine (Real.sqrt_le_iff ..).mpr ⟨hs, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  refine (Real.sqrt_le_iff .. |>.mp ?_).2
  exact Finset.single_le_sum (f := fun i => √|x i|) (fun _ _ => by positivity)
    (Finset.mem_univ i)


private lemma absorb {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → (1+t)^(n+1) ≤ M * exp (b * √t) := by
  let ε := b/(2*((n:ℝ)+1))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨((1+1/ε)^2)^(n+1), fun t ht => ?_⟩
  have h : √t ≤ (1/ε) * exp (ε*√t) := by
    simpa only [one_div, inv_mul_cancel_left₀ he.ne'] using
      mul_le_mul_of_nonneg_left (show ε*√t ≤ exp (ε*√t) by linarith [Real.add_one_le_exp (ε*√t)])
        (by positivity : 0 ≤ 1/ε)
  have h1 : 1 + √t ≤ (1+1/ε)*exp (ε*√t) := by
    rw [add_mul, one_mul]; gcongr; exact Real.one_le_exp (by positivity)
  have h2 : 1+t ≤ ((1+1/ε)*exp (ε*√t))^2 := by
    apply le_trans ?_ (pow_le_pow_left₀ (by positivity) h1 2)
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t]
  apply (pow_le_pow_left₀ (by positivity) h2 _).trans
  rw [mul_pow, mul_pow, ← pow_mul (exp _), ←Real.exp_nat_mul]
  refine le_of_eq (congrArg _ (congrArg exp ?_))
  push_cast
  unfold ε; field_simp


private lemma box_tail :
    ∃ c > 0, Integrable (fun x : ι → ℝ => (1 + ‖x‖) * exp (c * √‖x‖) * box x) := by
  obtain ⟨b,hb,k,bd⟩ := box_exp (ι := ι)
  let n := Module.finrank ℝ (ι → ℝ) + 1
  have hg : Integrable (fun x : ι → ℝ => (1+‖x‖) ^ (-(n:ℝ))) :=
    integrable_one_add_norm (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨M,h⟩ := absorb (half_pos hb) n
  refine ⟨b/2, half_pos hb, (hg.const_mul (M * exp k)).mono' ?_ ?_⟩
  · exact (Continuous.mul (by fun_prop) box_cont).aestronglyMeasurable

  · filter_upwards with x
    have hp := box_kernel.nonneg x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_natCast, ←div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    calc
      _ = (1+‖x‖)^(n+1)* exp (b/2 * √‖x‖) * box x := by ring
      _ ≤ (M * exp (b/2 * √‖x‖))* exp (b/2 * √‖x‖) * exp (-b * √‖x‖ + k) := by
        apply mul_le_mul_of_nonneg
        · exact mul_le_mul_of_nonneg_right (h _ (norm_nonneg _)) (by positivity)
        · exact bd x
        · positivity
        · positivity
      _ = _ := by rw [mul_assoc M, mul_assoc M, ←Real.exp_add, ←Real.exp_add]; ring_nf


public theorem exists_seed (ι : Type) [Fintype ι] : Nonempty (Seed ι) := by
  obtain ⟨c,hc,h⟩ := box_tail (ι := ι)
  have hi : Integrable (box (ι:=ι)) := by
    refine h.mono' box_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (box_kernel.nonneg x)]
    exact le_mul_of_one_le_left (box_kernel.nonneg x)
      (one_le_mul_of_one_le_of_one_le (by simp) (Real.one_le_exp (by positivity)))
  let m := ∫ x : ι → ℝ, box x
  have hm : 0 < m := integral_pos_of_integrable_nonneg_nonzero (x := 0)
    box_cont hi box_kernel.nonneg (by simp [box, uni_zero])
  exact ⟨{
    f := fun x => box x * m⁻¹
    P := _
    P_pos := by positivity
    kernel := box_kernel.scale (by positivity)
    mass := by rw [integral_mul_const]; exact mul_inv_cancel₀ hm.ne'
    c := c
    c_pos := hc
    tail := by simpa only [←mul_assoc] using h.mul_const m⁻¹
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Width

