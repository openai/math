module

public import OAI.Yamabe.Boundary.PoissonFourier
public import OAI.Yamabe.Boundary.PoissonRate
public import OAI.Yamabe.Boundary.TorusJetDefs
import Mathlib.Tactic.Module
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace OAI

/-!
Scaled extension operator, joint trace extension.
-/

public section
noncomputable section
namespace Yamabe.Boundary.Poisson

open Sobolev TorusJet Filter
open scoped Real ComplexConjugate Topology

private abbrev TangentialFrequency := Fin 3 → ℤ
private abbrev BulkFrequency := Fin 4 → ℤ
private def tail (p : BulkFrequency) : TangentialFrequency := fun i => p i.succ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def act (v w : E) : ℂ →L[ℝ] E :=
  Complex.reCLM.smulRight v - Complex.imCLM.smulRight w

private lemma act_def (v w : E) (z) : act v w z = z.re • v - z.im • w := rfl

private def hartleyCoefficient (χ φ : ℝ → ℝ) (p : BulkFrequency) : ℂ :=
  coeff (profileAt χ φ (mu (tail p))) (p 0)

/-- Four-torus Hartley coefficients: cosine Fourier coefficient of the scaled
normal profile times tangential coefficient, plus sine coefficient times
opposite tangential coefficient. -/
private def extensionCoefficient (χ φ : ℝ → ℝ) (y : TangentialFrequency → E)
    (p : BulkFrequency) : E :=
  act (y (tail p)) (y (-tail p)) (hartleyCoefficient χ φ p)

variable {χ φ : ℝ → ℝ}

private lemma tail_Ux (n : ℤ) (k : TangentialFrequency) : tail (prependNormal n k) = k :=
  funext fun _ => Fin.cons_succ ..

private lemma hartleyCoefficient_Ux (n : ℤ) (k : TangentialFrequency) :
    hartleyCoefficient χ φ (prependNormal n k) = coeff (profileAt χ φ (mu k)) n := by
  rw [hartleyCoefficient, tail_Ux]; rfl

private lemma tail_neg (p) : tail (-p) = -tail p := rfl

private lemma hartleyCoefficient_neg (p) : hartleyCoefficient χ φ (-p) = conj
    (hartleyCoefficient χ φ p) := by
  rw [hartleyCoefficient, tail_neg, mu_neg, Pi.neg_apply, coeff_neg]
  rfl

private lemma act_row (v w : E) (z : ℂ) (a b : ℝ) :
    a • act v w z - b • act w v (conj z) =
      act v w (z * ((a : ℂ) + (b : ℂ) * Complex.I)) := by
  simp only [act_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  module

private lemma extensionCoefficient_row (hc : Cut χ) (hp : Profile φ) (y : TangentialFrequency → E)
    (k) {t : ℝ} (ht : |t| < 1/2) :
    row (extensionCoefficient χ φ y) k t = profileAt χ φ (mu k) t • y k := by
  have h := (act (y k) (y (-k))).hasSum ((cut_profileAt hc hp (mu k)).synth ht)
  rw [act_def, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero] at h
  unfold row
  apply HasSum.tsum_eq
  refine h.congr_fun ?_
  intro n
  rw [extensionCoefficient, extensionCoefficient, tail_neg, tail_Ux, neg_neg, hartleyCoefficient_neg, hartleyCoefficient_Ux]
  exact act_row ..

/-! ### L² bound -/

private lemma sum_both (f : BulkFrequency → ℝ) (g : TangentialFrequency → ℝ)
    (h0 : ∀ p, 0 ≤ f p) (hg : Summable g)
    (h : ∀ k (S : Finset ℤ), ∑ n ∈ S, f (prependNormal n k) ≤ g k) :
    Summable f := by
  let e : TangentialFrequency × ℤ ≃ BulkFrequency := (Equiv.prodComm ..).trans (Fin.consEquiv (fun _ : Fin 4 => ℤ))
  apply e.summable_iff.mp
  refine (summable_prod_of_nonneg (fun _ => h0 _)).mpr ?_
  have hs (k : TangentialFrequency) : Summable (fun n => f (prependNormal n k)) :=
    summable_of_sum_le (fun _ => h0 _) (h k)
  exact ⟨hs, hg.of_nonneg_of_le (fun k => tsum_nonneg fun _ => h0 _)
    (fun k => le_of_tendsto' (hs k).hasSum (h k))⟩

private lemma base_part (hc : Cut χ) (hp : Profile φ)
    (q : ℂ → ℝ) (hq : ∀ z, |q z| ≤ ‖z‖)
    (y : Edge 0 E) :
    WeightedSquareSummable 0 (fun p => q (hartleyCoefficient χ φ p) • y.coef (tail p)) := by
  obtain ⟨C, hC, h⟩ := coeff_profileAt_bound hc hp
  obtain ⟨B, _, hb⟩ := mu_pow_bound (-1)
  have hy : Summable (fun k => (frequencyWeight (- (1/2)) k * ‖y.coef k‖)^2) := by
    simpa only [WeightedSquareSummable, Nat.cast_zero, zero_sub] using y.mem
  unfold WeightedSquareSummable
  simp only [frequencyWeight_zero, one_mul, norm_smul, Real.norm_eq_abs]
  refine sum_both _ _ (fun _ => sq_nonneg _) (hy.mul_left (C*B)) (fun k S => ?_)
  simp only [hartleyCoefficient_Ux, tail_Ux, mul_pow, ← Finset.sum_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  apply le_trans _ ((h _ (mu_pos k) S).trans ?_)
  · exact Finset.sum_le_sum fun _ _ =>
      pow_le_pow_left₀ (abs_nonneg _) (hq _) _
  · rw [mul_assoc, sq, ← frequencyWeight_add, show -(1/2:ℝ) + -(1/2) = -1 by norm_num]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.rpow_neg (mu_pos k).le] using hb k) hC

private lemma base (hc : Cut χ) (hp : Profile φ) (y : Edge 0 E) :
    WeightedSquareSummable 0 (extensionCoefficient χ φ y.coef) := by
  have h := (base_part hc hp Complex.re Complex.abs_re_le_norm y).sub
    (base_part hc hp Complex.im Complex.abs_im_le_norm (Modes.reflFreq y))
  unfold extensionCoefficient
  simpa only [Modes.coef_reflFreq, Pi.sub_def, extensionCoefficient, act_def] using h

/-! ### Higher regularity -/

private lemma step (u : BulkFrequency → E) (s : ℝ) (h : WeightedSquareSummable s u)
    (h' : ∀ i, WeightedSquareSummable s (fun p => -(2 * π * (p i : ℝ)) • u (-p))) :
    WeightedSquareSummable (s+1) u := by
  let a : Modes _ _ s := ⟨u, h⟩
  let b (i) : Modes _ _ s := ⟨_, h' i⟩
  have eq := Modes.coef_ungraph (show s+1 ≤ s+1 from le_rfl) a b (fun _ _ => rfl)
  change WeightedSquareSummable (s+1) a.coef
  rw [← eq]
  exact Modes.mem _

private lemma extensionCoefficient_dn (hc : Cut χ) (hp : Profile φ)
    (y : TangentialFrequency → E) (p : BulkFrequency) :
    -(2 * π * (p 0 : ℝ)) • extensionCoefficient χ φ y (-p) =
      extensionCoefficient (deriv χ) φ y p +
        extensionCoefficient χ (deriv φ) (fun k => mu k • y k) p := by
  let k := tail p
  let A := act (y k) (y (-k))
  let r := 2 * π * (p 0 : ℝ)
  calc
    _ = A ((r : ℂ) * Complex.I * hartleyCoefficient χ φ p) := by
      change -r • _ = act (y (tail p)) (y (-tail p)) _
      rw [extensionCoefficient, tail_neg, neg_neg, hartleyCoefficient_neg]
      simp only [act_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
      module
    _ = A (hartleyCoefficient (deriv χ) φ p) + A (mu k • hartleyCoefficient χ (deriv φ) p) := by
      rw [← map_add]
      exact congrArg A (coeff_profileAt_der hc hp (mu k) (p 0)).symm
    _ = _ := by
      rw [map_smul]
      refine congrArg (_ + ·) ?_
      simp only [A, k, extensionCoefficient, act_def, mu_neg]
      module

private lemma extensionCoefficient_dt (y : TangentialFrequency → E) (p : BulkFrequency) (i : Fin 3) :
    -(2 * π * (p i.succ : ℝ)) • extensionCoefficient χ φ y (-p) =
      extensionCoefficient χ φ (fun k => -(2 * π * (k i : ℝ)) • y (-k)) p := by
  change -(2 * π * (tail p i : ℝ)) • _ = _
  simp only [extensionCoefficient, act_def, tail_neg, neg_neg, hartleyCoefficient_neg, Pi.neg_apply,
    Int.cast_neg, Complex.conj_re, Complex.conj_im]
  module

private lemma extensionCoefficient_mem (hc : Cut χ) (hp : Profile φ) (m : ℕ)
    (y : Edge m E) : WeightedSquareSummable (m : ℝ) (extensionCoefficient χ φ y.coef) := by
  induction m generalizing χ φ with
  | zero => simpa using base hc hp y
  | succ m ih =>
    have hl : (m : ℝ) - 1/2 ≤ (m.succ : ℝ) - 1/2 := by push_cast; linarith
    have hd : (m : ℝ) - 1/2 + 1 ≤ (m.succ : ℝ) - 1/2 := by push_cast; linarith
    conv => lhs; rw [Nat.cast_succ]
    refine step _ _ ?_ ?_
    · simpa only [Modes.coef_lower] using ih hc hp (Modes.lower hl y)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h := (ih hc.der hp (Modes.lower hl y)).add (ih hc hp.der (muDrop m y))
        simpa only [extensionCoefficient_dn hc hp, Modes.coef_lower, coef_muDrop, Pi.add_def] using h
      · have h := ih hc hp (Modes.derivative hd j y)
        rw [show (Modes.derivative hd j y).coef = _ from funext (Modes.coef_derivative hd j y)] at h
        simpa only [extensionCoefficient_dt] using h

/-! ### Extension operator -/

private def extLin (hc : Cut χ) (hp : Profile φ) (m : ℕ) :
    Edge m E →ₗ[ℝ] Bulk m E where
  toFun y := ⟨_, extensionCoefficient_mem hc hp m y⟩
  map_add' y z := by
    apply Modes.ext
    funext p
    simp only [Modes.coef_add, Pi.add_apply, extensionCoefficient, act_def]
    module
  map_smul' r y := by
    apply Modes.ext
    funext p
    simp only [RingHom.id_apply, Modes.coef_smul, Pi.smul_apply, extensionCoefficient, act_def]
    module

variable [CompleteSpace E]

def extend (hc : Cut χ) (hp : Profile φ) (m : ℕ) :
    Edge m E →L[ℝ] Bulk m E where
  __ := extLin hc hp m
  cont := by
    refine (extLin (E := E) hc hp m).continuous_of_seq_closed_graph (fun u x v hu hv => ?_)
    apply Modes.ext
    funext p
    have h1 := ((Modes.coefL p).continuous.tendsto v).comp hv
    have hg (k) : Continuous (fun y : Edge m E => y.coef k) := by
      simp only [← Modes.coefL_apply]
      exact (Modes.coefL k).continuous
    have hc' : Continuous (fun y : Edge m E => extensionCoefficient χ φ y.coef p) := by
      simp only [extensionCoefficient, act_def]
      exact (continuous_const.smul (hg _)).sub (continuous_const.smul (hg _))
    simp only [Function.comp_def, Modes.coefL_apply] at h1
    exact tendsto_nhds_unique h1 ((hc'.tendsto x).comp hu)

lemma row_extend (hc : Cut χ) (hp : Profile φ) (m : ℕ)
    (y : Edge m E) (k) {t : ℝ} (ht : |t| < 1/2) :
    row (extend hc hp m y).coef k t = (χ t * φ (mu k * t)) • y.coef k :=
  extensionCoefficient_row hc hp y.coef k ht

private lemma rapid_extend (hc : Cut χ) (hp : Profile φ) (m : ℕ)
    (y : Edge m E) (hy : RapidDecay y.coef) :
    RapidDecay (extend hc hp m y).coef := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt s
  exact (extensionCoefficient_mem hc hp n (E := E) ⟨_, hy _⟩).mono hn.le

/-! ### HasJointExtension jets -/

variable (E) in
/-- Joint extension of normal jets on the four-torus, preserving smoothness. -/
theorem _root_.OAI.Yamabe.Boundary.TorusJet.hasJointExtension : HasJointExtension E := by
  intro m i hi
  obtain ⟨χ, hc, hχ⟩ := exists_cut
  let q := (i.factorial : ℝ)⁻¹
  let φ (t : ℝ) := χ t * (t^i * q)
  have hp : Profile φ := (hc.mul ((contDiff_id.pow i).mul contDiff_const)).profile
  let S : Edge (m-i) E ≃L[ℝ] Edge m E := muScale _ _
  have hs (x : Edge (m-i) E) : (S x).coef =
      fun k => ((mu k ^ i)⁻¹ : ℝ) • x.coef k := by
    unfold S
    rw [coef_muScale]
    funext k
    rw [show ((m-i : ℕ) : ℝ) - 1/2 - (m - 1/2) = -(i : ℝ) by rw [Nat.cast_sub hi.le]; ring,
      Real.rpow_neg (mu_pos k).le, Real.rpow_natCast]
  refine ⟨(extend hc hp m).comp S.toContinuousLinearMap, ?_, ?_⟩
  · intro x j _
    change traceCoefficient (extend hc hp m (S x)).coef j = _
    funext k
    have he : row (extend hc hp m (S x)).coef k =ᶠ[𝓝 0]
        (fun t => t^i • q • x.coef k) := by
      have h0 : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1/4 :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
      have ht : Tendsto (fun t => mu k * t) (𝓝 0) (𝓝 0) := by
        simpa [Pi.mul_def] using (continuous_const.mul continuous_id :
          Continuous (fun t => mu k * t)).tendsto 0
      filter_upwards [h0, ht.eventually h0] with t h1 h2
      rw [row_extend _ _ _ _ _ (h1.trans (by norm_num)), hs]
      unfold φ
      rw [hχ _ h1.le, hχ _ h2.le, one_mul, one_mul, mul_pow, smul_smul, smul_smul]
      congr 1
      rw [mul_assoc _ _ q, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero i (mu_pos k).ne'), one_mul]
    have hd : ContDiffAt ℝ (j : WithTop ℕ∞) (fun t : ℝ => t^i) 0 := by fun_prop
    rw [traceCoefficient, he.iteratedDeriv_eq j, iteratedDeriv_smul_const hd, iteratedDeriv_fun_pow_zero]
    by_cases h : j = i
    · rw [ite_eq_left h, ite_eq_left h]
      exact smul_inv_smul₀ (by exact_mod_cast (Nat.factorial_ne_zero i)) _
    · simp [h]
  · intro x hx
    refine rapid_extend hc hp m (S x) ?_
    intro s
    rw [hs]
    exact (hx s).of_le_norm 1 (fun k => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos (mu_pos k) _))]
      exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀
        (one_le_pow₀ (one_le_mu k))) (norm_nonneg _))

end Yamabe.Boundary.Poisson

end

end

end OAI
