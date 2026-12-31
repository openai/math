module

public import OAI.NumberTheory.Langlands.GaussianClip
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Rademacher vs Gaussian width

The Rademacher width (sign average) is always bounded by a constant times
the Gaussian one. In the other direction we give a bound with a tail
cost controlled by the second moment and maximal variance.

Proof: the sign average as a function of the individual amplitudes
admits unconditional support forms. Thus averaging over Gaussian
amplitudes only improves on using the mean amplitude. Conversely, using
a large fixed amplitude also dominates using clipped Gaussian amplitudes;
the remaining Gaussian tails have small mean-square cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory ProbabilityTheory GaussianRows
open scoped BigOperators Classical

namespace GaussianRows

private def sgn (b : Bool) : ℝ := if b then -1 else 1

def signed {A : Type} (b : A → Bool) (g : A → ℝ) (i : A) : ℝ :=
  (if b i then -1 else 1) * g i

theorem signed_twice {A : Type} (b c : A → Bool) (g : A → ℝ) :
    signed b (signed c g) = signed (fun i => b i ^^ c i) g := by
  ext i
  simp only [signed]
  by_cases hb : b i <;> by_cases hc : c i <;> simp [hb,hc]

theorem signed_std {A : Type} [Fintype A] (b : A → Bool) :
    MeasurePreserving (signed b) (std A) (std A) := by
  refine measurePreserving_pi _ _ (f := fun i x => sgn (b i) * x) ?_
  intro i
  constructor
  · exact measurable_const.mul measurable_id'
  · cases b i <;> simp [sgn, gaussianReal_map_neg]

end GaussianRows

namespace Score

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {I : Type} [Fintype I] {X : I → C} (F : Score (Sb (bipro X))) (Z : GaussianRows I)

def rwidth (g : Z.Col → ℝ) :=
  𝔼 b, F.width (Z.draw (signed b g))

theorem rwidth_signed (c : Z.Col → Bool) (g) :
    F.rwidth Z (signed c g) = F.rwidth Z g := by
  let φ (b : Z.Col → Bool) := fun i => b i ^^ c i
  have h : Function.Involutive φ := fun b => funext fun i => by simp [φ]
  refine Fintype.expect_equiv h.toPerm _ _ fun b => ?_
  rw [signed_twice]; rfl

variable {F}

private theorem rwidth_support_one (hf : F.L2) (b : Z.Col → Bool) (g : Z.Col → ℝ) :
    ∃ c : Z.Col → ℝ, F.width (Z.draw (signed b g)) = ∑ i, g i * c i ∧
      ∀ x, ∑ i, x i * c i ≤ F.width (Z.draw (signed b x)) := by
  obtain ⟨o,p,hp⟩ := exists_width_eq (X := X) (Z.draw (signed b g))
  let d := fun i => F.support p i - F.support o i
  let c := fun a => ∑ i, Z.row i a * (if b a then -1 else 1) * d i
  have h (x : Z.Col → ℝ) : ∑ a, x a * c a = ∑ i, Z.draw (signed b x) i * d i := by
    simp only [c, draw, signed, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  exact ⟨c, (hp F hf).trans (h g).symm, fun x => (h x).trans_le (le_width hf ..)⟩

theorem rwidth_support (hf : F.L2) (g : Z.Col → ℝ) :
    ∃ c : Z.Col → ℝ, F.rwidth Z g = ∑ i, g i * c i ∧
      ∀ x, ∑ i, |x i| * |c i| ≤ F.rwidth Z x := by
  choose d hd hd' using fun b => rwidth_support_one Z hf b g
  let c := fun i => 𝔼 b, d b i
  have h (x : Z.Col → ℝ) : ∑ i, x i * c i = 𝔼 b, ∑ i, x i * d b i := by
    simp only [c, Finset.mul_expect]
    rw [Finset.expect_sum_comm]
  refine ⟨c, ?_, fun x => ?_⟩
  · rw [h]; simp only [rwidth, hd]
  let s := fun i => decide (x i * c i < 0)
  rw [← F.rwidth_signed Z s x]
  have he (i) : |x i| * |c i| = signed s x i * c i := by
    rw [← abs_mul, signed, mul_assoc]
    simp only [s, decide_eq_true_eq]
    split
    · simpa using abs_of_neg (by assumption : x i * c i < 0)
    · simpa using abs_of_nonneg (le_of_not_gt (by assumption : ¬x i * c i < 0))
  simp_rw [he, h]
  exact Finset.expect_le_expect fun _ _ => hd' _ _

private theorem int_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hm : MeasurePreserving f μ ν) (hi : Integrable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hm.map_eq] at hi ⊢
  exact (integral_map hm.measurable.aemeasurable hi.aestronglyMeasurable).symm

private theorem integral_rwidth_aux {p : (Z.Col → ℝ) → (Z.Col → ℝ)}
    (hp : ∀ b g, signed b (p g) = p (signed b g))
    (hi : Integrable (fun g => F.width (Z.draw (p g))) (std Z.Col)) :
    Integrable (fun g => F.rwidth Z (p g)) (std Z.Col) ∧
      ∫ g, F.rwidth Z (p g) ∂std Z.Col =
        ∫ g, F.width (Z.draw (p g)) ∂std Z.Col := by
  simp only [rwidth, hp, Fintype.expect_eq_sum_div_card]
  have h (b) : Integrable (fun g => F.width (Z.draw (p (signed b g)))) (std Z.Col) :=
    ((signed_std b).integrable_comp hi.aestronglyMeasurable).mpr hi
  refine ⟨(integrable_finsetSum _ fun _ _ => h _).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun _ _ => h _),
    ← Fintype.expect_eq_sum_div_card]
  have hb (b) := int_mp (signed_std b) hi
  simp [hb]

private theorem integral_rwidth (hf : F.L2) :
    Integrable (F.rwidth Z) (std Z.Col) ∧
      ∫ g, F.rwidth Z g ∂std Z.Col = F.gwidth Z :=
  integral_rwidth_aux Z (p := id) (by simp) (integrable_width hf Z)

theorem mul_rwidth_le_gwidth (hf : F.L2) :
    absMean * F.rwidth Z 1 ≤ F.gwidth Z := by
  obtain ⟨c, hc, hle⟩ := rwidth_support Z hf 1
  have hi : Integrable (fun x => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable (by simp)).abs
  have hev := measurePreserving_eval (fun _ : Z.Col => gaussianReal 0 1)
  have hci (i : Z.Col) : Integrable (fun g => |g i| * |c i|) (std Z.Col) :=
    (((hev i).integrable_comp hi.aestronglyMeasurable).mpr hi).mul_const _
  rw [← (integral_rwidth Z hf).2, hc]
  refine le_trans ?_ (integral_mono (integrable_finsetSum _ fun i _ => hci i)
    (integral_rwidth Z hf).1 hle)
  rw [Finset.mul_sum, integral_finsetSum _ (fun i _ => hci i)]
  apply Finset.sum_le_sum
  intro i _
  have h : ∫ g, |g i| ∂std Z.Col = absMean := int_mp (hev i) hi
  rw [integral_mul_const, h, Pi.one_apply, one_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) absMean_pos.le


omit [Fintype I] in
private theorem draw_sq (i : I) {p : ℝ → ℝ}
    (hp : MemLp p 2 (gaussianReal 0 1)) (h0 : ∫ x, p x ∂gaussianReal 0 1 = 0) :
    MemLp (fun g => Z.draw (p ∘ g) i) 2 (std Z.Col) ∧
    (∫ g, Z.draw (p ∘ g) i ^ 2 ∂std Z.Col) =
      Z.var i * ∫ x, p x ^ 2 ∂gaussianReal 0 1 := by
  let x := fun a t => Z.row i a * p t
  have hx (a) : MemLp (x a) 2 (gaussianReal 0 1) := hp.const_mul _
  let y := fun a (g : Z.Col → ℝ) => x a (g a)
  have hev := measurePreserving_eval (fun _ : Z.Col => gaussianReal 0 1)
  have hy (a) : MemLp (y a) 2 (std Z.Col) := (hx a).comp_measurePreserving (hev a)
  let D := fun g => ∑ a, y a g
  have hD : MemLp D 2 (std Z.Col) := memLp_finsetSum _ fun a _ => hy a
  refine ⟨hD, ?_⟩
  have hd : ∫ g, D g ∂std Z.Col = 0 := by
    unfold D
    rw [integral_finsetSum _ (fun a _ => (hy a).integrable (by norm_num))]
    refine Finset.sum_eq_zero fun a _ => ?_
    refine (int_mp (hev a) ((hx a).integrable (by norm_num))).trans ?_
    simp [x, integral_const_mul, h0]
  have hv : Var[D; std Z.Col] = ∑ a, Var[x a; gaussianReal 0 1] := by
    rw [show D = ∑ a, y a from by ext; simp [D]]
    exact variance_sum_pi hx
  rw [variance_eq_sub hD, hd, zero_pow (by decide), sub_zero] at hv
  refine hv.trans ?_
  rw [var, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold x
  rw [variance_const_mul, variance_eq_sub hp, h0, zero_pow (by decide), sub_zero]
  rfl

private theorem excess_odd {T : ℝ} (hT : 0 ≤ T) (x) :
    excess T (-x) = -excess T x := by
  unfold excess trunc
  grind

private theorem integral_excess {T} (hT : 0 ≤ T) :
    ∫ x, excess T x ∂gaussianReal 0 1 = 0 := by
  have h : MeasurePreserving (fun x => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id'.neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have he := int_mp h ((memLp_excess hT).integrable (by norm_num))
  simp_rw [excess_odd hT, integral_neg] at he
  linarith

private theorem rwidth_excess (hf : F.L2) {T} (hT : 0 ≤ T) (g) :
    F.rwidth Z g ≤ T * F.rwidth Z 1 + F.rwidth Z (excess T ∘ g) := by
  obtain ⟨c,hc,h⟩ := rwidth_support Z hf g
  rw [hc]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (h _) hT) (h _))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.one_apply, abs_one, one_mul, Function.comp_apply, ← add_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h' := abs_add_le (trunc T (g i)) (excess T (g i))
  rw [show trunc T (g i) + excess T (g i) = g i from by unfold excess; ring] at h'
  exact h'.trans (add_le_add (abs_trunc hT _) le_rfl)

/-- If the rows have RMS at most r, Gaussian width is controlled by Rademacher
width up to a term small compared with r times RMS of the score. -/
theorem gwidth_le_rwidth (hf : F.L2) {T r} (hT : 0 < T) (hr : 0 ≤ r)
    (hv : ∀ i, Z.var i ≤ r^2) :
    F.gwidth Z ≤ T * F.rwidth Z 1 + 2 * (r * (M8 / T^3)) * F.nd2 0 := by
  let p := fun g : Z.Col → ℝ => excess T ∘ g
  have hp (b g) : signed b (p g) = p (signed b g) := by
    ext i
    simp only [signed, p, Function.comp_apply]
    split <;> simp [excess_odd hT.le]
  have hi (i) := draw_sq Z i (memLp_excess hT.le) (integral_excess hT.le)
  have hw : Integrable (fun g => F.width (Z.draw (p g))) (std Z.Col) :=
    (isGauge_width hf).integrable
      (integrable_pi_iff.mpr fun i => (hi i).1.integrable (by norm_num))
  obtain ⟨he, he'⟩ := integral_rwidth_aux Z hp hw
  obtain ⟨hu, hu'⟩ := integral_rwidth Z hf
  rw [← hu']
  refine (integral_mono hu (Integrable.add (integrable_const _) he)
    (rwidth_excess Z hf hT.le)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) he, integral_const, he', probReal_univ, one_smul]
  refine add_le_add le_rfl ?_
  have hi' (i) : MemLp (fun g => Z.draw (p g) i) 2 (std Z.Col) := (hi i).1
  refine (integral_mono hw ((((memLp_chargeRms X hi').integrable (by norm_num)).const_mul
    2).mul_const _) (fun _ => width_le hf _)).trans ?_
  rw [integral_mul_const, integral_const_mul]
  have : 0 ≤ F.nd2 0 := by unfold nd2 d2; positivity
  gcongr
  refine integral_chargeRms_le X hi' (mul_nonneg hr
    (div_nonneg M8_nonneg (by positivity))) ?_
  intro i
  refine (hi i).2.trans_le ?_
  rw [mul_pow]
  exact mul_le_mul (hv i) (integral_excess_sq hT)
    (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)

end OAI.NumberTheory.Langlands.Score
