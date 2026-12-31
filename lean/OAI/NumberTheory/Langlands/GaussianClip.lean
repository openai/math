module

public import OAI.NumberTheory.Langlands.GaussianWidth

/-!
# Gaussian width continuity by clipping

Sharper control than by `d₂` alone if much of the distance is carried by
thin tails. Used for noncollapse and moment improvement in Paper 1.
Allow different moment choices for the clipping bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory ProbabilityTheory

namespace GaussianRows

def trunc (T x : ℝ) := min T (max x (-T))

def excess (T x : ℝ) := x - trunc T x

variable (T : ℝ)

@[fun_prop] theorem continuous_trunc : Continuous (trunc T) := by
  unfold trunc; fun_prop

@[fun_prop] theorem continuous_excess : Continuous (excess T) :=
  continuous_id.sub (continuous_trunc _)

theorem monotone_trunc : Monotone (trunc T) := by
  intro x y h
  unfold trunc
  gcongr

theorem monotone_excess : Monotone (excess T) := by
  intro x y h
  unfold excess trunc
  grind

variable {T : ℝ}

theorem abs_trunc (h : 0 ≤ T) (x : ℝ) : |trunc T x| ≤ T :=
  abs_le.mpr ⟨le_min (by linarith) (le_max_right ..), min_le_left ..⟩

theorem abs_excess (h : 0 ≤ T) (x : ℝ) : |excess T x| ≤ |x| := by
  unfold excess trunc
  grind

theorem memLp_excess (h : 0 ≤ T) :
    MemLp (excess T) 2 (gaussianReal 0 1) := by
  have hi : MemLp id 2 (gaussianReal 0 1) := by simpa using
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  exact hi.mono (continuous_excess _).aestronglyMeasurable
    (Filter.Eventually.of_forall (abs_excess h))

def M8 : ℝ := Real.sqrt (∫ x : ℝ, x^8 ∂gaussianReal 0 1)

theorem M8_nonneg : 0 ≤ M8 := Real.sqrt_nonneg _

def clipK (n : ℕ) : ℝ :=
  Real.sqrt (∫ x : ℝ, x^(2 + n*2) ∂gaussianReal 0 1)

theorem clipK_nonneg (n : ℕ) : 0 ≤ clipK n := Real.sqrt_nonneg _

theorem integral_excess_sq_k (n : ℕ) (h : 0 < T) :
    ∫ x, (excess T x)^2 ∂gaussianReal 0 1 ≤ (clipK n / T^n)^2 := by
  have even : Even (2 + n*2) := by exact ⟨1+n,by omega⟩
  rw [div_pow, le_div_iff₀ (by positivity), ← integral_mul_const, clipK,
    Real.sq_sqrt (integral_nonneg fun x => even.pow_nonneg _)]
  apply integral_mono (((memLp_excess h.le).integrable_sq).mul_const _)
  · have hh : MemLp id (Nat.cast (2 + n*2)) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) (Nat.cast (2 + n*2)))
    exact (hh.integrable_norm_pow (by omega)).congr
      (Filter.Eventually.of_forall fun x => even.pow_abs _)
  intro x
  rcases le_total |x| T with hx|hx
  · have e : excess T x = 0 := by unfold excess trunc; grind
    simp [e]; exact even.pow_nonneg _
  · calc
      excess T x ^ 2 * (T ^ n) ^ 2
          = |excess T x| ^ 2 * (T ^ n) ^ 2 := by simp
      _ ≤ |x| ^ 2 * (|x| ^ n) ^ 2 := mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) (abs_excess h.le _) _) (by gcongr)
        (by positivity) (by positivity)
      _ = |x| ^ (2 + n*2) := by rw [pow_add, pow_mul]
      _ = x ^ (2 + n*2) := Even.pow_abs even _

theorem integral_excess_sq (h : 0 < T) :
    ∫ x, (excess T x)^2 ∂gaussianReal 0 1 ≤ (M8 / T^3)^2 :=
  integral_excess_sq_k 3 h

end GaussianRows

namespace Score

open GaussianRows

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {I : Type} [Fintype I] {X : I → C} {F G : Score (Sb (bipro X))}

theorem width_split (hf : F.L2) {p q : ℝ → ℝ} (hp : Monotone p) (hq : Monotone q)
    (hs : ∀ x, p x + q x = x) (x : I → ℝ) :
    F.width (p ∘ x) + F.width (q ∘ x) = F.width x := by
  obtain ⟨o, ho⟩ := exists_antitone_order x
  have hp' := hp.comp_antitone ho
  have hq' := hq.comp_antitone ho
  obtain ⟨l, hl⟩ := exists_antitone_order (-x)
  rw [width_eq hf o ho l hl,
    width_eq hf o hp' l (fun _ _ h => neg_le_neg (hp (neg_le_neg_iff.mp (hl h)))),
    width_eq hf o hq' l (fun _ _ h => neg_le_neg (hq (neg_le_neg_iff.mp (hl h)))),
    ← Finset.sum_add_distrib]
  simp only [Function.comp_apply, ← add_mul, hs]

theorem abs_sub_gwidth_tail_k (n : ℕ) (hf : F.L2) (hg : G.L2) (Z : GaussianRows I)
    (hv : ∀ i, Z.var i = 1) {T : ℝ} (hT : 0 < T) :
    |F.gwidth Z - G.gwidth Z| ≤ 2 * T * F.nd1 G + 2 * (clipK n / T^n) * F.nd2 G := by
  have he (x : ℝ) : trunc T x + excess T x = x := by unfold excess; ring
  let r := fun g => excess T ∘ Z.draw g
  have hZi (i) : (std Z.Col).map (Z.draw · i) = gaussianReal 0 1 := by
    rw [map_draw_eval, hv, Real.toNNReal_one]
  have hm (i) : AEMeasurable (Z.draw · i) (std Z.Col) :=
    ((continuous_apply i).comp Z.continuous_draw).aemeasurable
  have hi (i) : MemLp (r · i) 2 (std Z.Col) :=
    MemLp.comp_of_map (g := excess T) (by rw [hZi]; exact memLp_excess hT.le) (hm i)
  have hri := (memLp_chargeRms X hi).integrable (by norm_num)
  have hav : ∫ g, chargeRms X (r g) ∂std Z.Col ≤ clipK n / T^n := by
    apply integral_chargeRms_le X hi (div_nonneg (clipK_nonneg n) (by positivity))
    intro i
    simpa only [r, Function.comp_apply, ← integral_map (f := fun x => excess T x ^ 2) (hm i)
      ((continuous_excess T).pow 2).aestronglyMeasurable, hZi] using integral_excess_sq_k n hT
  unfold gwidth
  rw [← integral_sub (integrable_width hf Z) (integrable_width hg Z)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ g, (2 * T * F.nd1 G + 2 * chargeRms X (r g) * F.nd2 G) ∂std Z.Col := by
      refine integral_mono ((integrable_width hf Z).sub (integrable_width hg Z)).abs
        ((integrable_const _).add ((hri.const_mul _).mul_const _)) ?_
      intro g
      change |F.width _ - G.width _| ≤ _
      rw [← width_split hf (monotone_trunc _) (monotone_excess _) he,
        ← width_split hg (monotone_trunc _) (monotone_excess _) he,
        add_sub_add_comm]
      exact (abs_add_le ..).trans (add_le_add
        (abs_width_sub_le_d1 hf hg hT.le (fun _ => abs_trunc hT.le _))
        (abs_width_sub_le hf hg _))
    _ ≤ _ := by
      rw [integral_add (integrable_const _) ((hri.const_mul _).mul_const _),
        integral_const, integral_mul_const, integral_const_mul]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      have : 0 ≤ F.nd2 G := by unfold nd2 d2; positivity
      gcongr

theorem abs_sub_gwidth_tail (hf : F.L2) (hg : G.L2) (Z : GaussianRows I)
    (hv : ∀ i, Z.var i = 1) {T : ℝ} (hT : 0 < T) :
    |F.gwidth Z - G.gwidth Z| ≤ 2 * T * F.nd1 G + 2 * (M8 / T^3) * F.nd2 G :=
  abs_sub_gwidth_tail_k 3 hf hg Z hv hT

end OAI.NumberTheory.Langlands.Score
