module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Cover.Torus
public import Mathlib.Analysis.PSeries

/-!
# Fourier covering: bounding the tail of the Fourier series

Suppose the dual frequencies, mapped into complex coordinates after scaling,
have product separation ≥ 1. Use three segments per real coordinate. One pays
for the product of norms; the other two ensure summability via a simple packing
bound. This gives a constant uniform in dimension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Cover

def weight (i : ℤ) : ℝ := 4 * (1 / (↑(2 * i + 1 : ℤ) : ℝ) ^ 2)

lemma weight_nonneg (i : ℤ) : 0 ≤ weight i := by unfold weight; positivity

def weightSum : ℝ := ∑' i, weight i

lemma summable_weight : Summable weight := by
  have hi : Function.Injective (fun i : ℤ => 2 * i + 1) := by
    intro i j e
    dsimp at e
    omega
  exact ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).comp_injective hi).mul_left _

lemma weight_bound {α ι : Type*} [Fintype ι] (s : Finset α)
    {f : α → ι → ℤ} (hf : Function.Injective f) :
    ∑ a ∈ s, ∏ i, weight (f a i) ≤ weightSum ^ Fintype.card ι := by
  classical
  let t (i : ι) := s.image (fun a => f a i)
  have sub : s.image f ⊆ Fintype.piFinset t := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ ha)
  calc
    _ = ∑ b ∈ s.image f, ∏ i, weight (b i) := (Finset.sum_image hf.injOn).symm
    _ ≤ ∏ i, ∑ j ∈ t i, weight j := by
      rw [Finset.prod_univ_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => weight_nonneg _)
    _ ≤ ∏ _i : ι, weightSum :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => weight_nonneg _)
        (fun _ _ => summable_weight.sum_le_tsum _ (fun _ _ => weight_nonneg _))
    _ = _ := by simp

def B : ℝ := max 4 (4 * weightSum ^ 2)

lemma four_le_B : 4 ≤ B := le_max_left ..

lemma B_pos : 0 < B := lt_of_lt_of_le (by norm_num) four_le_B

lemma norm_factor_sq (a : ℝ) : ‖factor (B * a)‖ ^ 2 ≤ weight ⌊2 * a⌋ := by
  let i := 2 * ⌊2 * a⌋ + 1
  have hi : (i : ℝ) ≠ 0 := by
    exact_mod_cast (by dsimp [i]; omega : i ≠ 0)
  have hf : |(i : ℝ)| ≤ 4 * |a| + 1 := by
    dsimp [i]
    push_cast
    rw [abs_le]
    constructor
    · linarith [Int.lt_floor_add_one (2 * a), neg_le_abs a]
    · linarith [Int.floor_le (2 * a), le_abs_self a]
  have hf' : |(i : ℝ)| ≤ |B * a| + 1 := by
    rw [abs_mul, abs_of_pos B_pos]
    exact hf.trans (by gcongr; exact four_le_B)
  change _ ≤ 4 * (1 / (i : ℝ) ^ 2)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (sq_pos_of_ne_zero hi),
      ← sq_abs (i : ℝ), ← mul_pow]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (mul_le_mul_of_nonneg_left hf' (norm_nonneg _)).trans ?_
  rw [mul_add, mul_one]
  linarith [norm_factor_mul_le (B * a), norm_factor_le (B * a)]

/-- Real or imaginary component. -/
def part (z : ℂ) (b : Bool) : ℝ := if b then z.re else z.im

lemma part_factor_mul (z : ℂ) :
    (∏ b, ‖factor (B * part z b)‖) * ‖z‖ ≤ 2 / B := by
  let f (a : ℝ) := ‖factor (B * a)‖
  have h (a b : ℝ) : f a * f b * |a| * B ≤ 1 := by
    rw [mul_comm (f a), mul_assoc (f b), mul_assoc (f b), mul_assoc (f a),
      mul_comm |a|, ← abs_of_pos B_pos, ← abs_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (norm_factor_le _)).trans (norm_factor_mul_le _)
  rw [Fintype.prod_bool, le_div_iff₀ B_pos]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Complex.norm_le_abs_re_add_abs_im z) (by positivity)) B_pos.le).trans ?_
  change f z.re * f z.im * (|z.re| + |z.im|) * B ≤ 2
  linarith [h z.re z.im, h z.im z.re]

variable {d : Type*} [Fintype d] [Nonempty d]

/-- Coordinate box index of a frequency. -/
def key (w : d → ℂ) (j : d × Bool) : ℤ := ⌊2 * part (w j.1) j.2⌋

lemma key_ne {w w' : d → ℂ} (sep : 1 ≤ ∏ i, ‖w i - w' i‖) : key w ≠ key w' := by
  intro he
  have h (x y : ℝ) (e : ⌊2 * x⌋ = ⌊2 * y⌋) : |x - y| < 1 / 2 := by
    have l := Int.floor_le (2 * x)
    have u := Int.lt_floor_add_one (2 * x)
    rw [e] at l u
    exact abs_lt.mpr (by
      constructor
      · linarith [Int.lt_floor_add_one (2 * y)]
      · linarith [Int.floor_le (2 * y)])
  have h' (i : d) : ‖w i - w' i‖ < 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [← add_halves (1 : ℝ), Complex.sub_re, Complex.sub_im]
    exact add_lt_add (h _ _ (congrFun he (i, true))) (h _ _ (congrFun he (i, false)))
  classical
  obtain ⟨i⟩ := ‹Nonempty d›
  apply sep.not_gt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (h' j).le))).trans_lt (h' i)

omit [Nonempty d] in
lemma factor_product (w : d → ℂ) (sep : 1 ≤ ∏ i, ‖w i‖) :
    (∏ j : d × Bool, ‖factor (B * part (w j.1) j.2)‖) ≤ (2 / B) ^ Fintype.card d := by
  rw [Fintype.prod_prod_type]
  refine (le_mul_of_one_le_right (by positivity) sep).trans ?_
  rw [← Finset.prod_mul_distrib]
  simpa only [Finset.prod_const, Finset.card_univ] using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ _ => by positivity) (fun i _ => part_factor_mul (w i))

abbrev Slots (d : Type*) := (d × Bool) × Fin 3

omit [Nonempty d] in
lemma coeff_le (v : Slots d → d → ℝ) (k : d → ℤ) (w : d → ℂ)
    (sep : 1 ≤ ∏ i, ‖w i‖)
    (dot : ∀ j, (∑ i, k i * v j i) = B * part (w j.1.1) j.1.2) :
    ‖coeff v k‖ ≤ (2 / B) ^ Fintype.card d * ∏ j, weight (key w j) := by
  rw [coeff, norm_prod, Fintype.prod_prod_type]
  simp only [dot, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [show 3 = 1 + 2 from rfl, pow_add, pow_one, Finset.prod_mul_distrib]
  refine mul_le_mul (factor_product w sep) ?_ (by positivity)
    (pow_nonneg (div_nonneg (by norm_num) B_pos.le) _)
  exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => norm_factor_sq _)

/-- Covering criterion. -/
theorem covers (w : (d → ℤ) → d → ℂ) (v : Slots d → d → ℝ) (h0 : w 0 = 0)
    (sep : ∀ k k', k ≠ k' → 1 ≤ ∏ i, ‖w k i - w k' i‖)
    (dot : ∀ k j, (∑ i, (k i : ℤ) * v j i) = B * part (w k j.1.1) j.1.2)
    (x : UnitAddTorus d) : ∃ t, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ path v t = x := by
  refine covers_of_tail v (fun s hs => ?_) x
  have hi : Function.Injective (fun k => key (w k)) :=
    fun k k' e => by_contra fun ne => key_ne (sep _ _ ne) e
  have hc (k) (hk : k ∈ s) := coeff_le v k (w k)
    (by simpa [h0] using sep k 0 (ne_of_mem_of_not_mem hk hs)) (dot k)
  refine (Finset.sum_le_sum hc).trans ?_
  rw [← Finset.mul_sum]
  have hp := B_pos
  refine (mul_le_mul_of_nonneg_left (weight_bound s hi) (by positivity)).trans ?_
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm _ 2, pow_mul, ← mul_pow]
  have h : 2 / B * weightSum ^ 2 ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith [show 4 * weightSum ^ 2 ≤ B from le_max_right ..]
  exact (pow_le_pow_left₀ (by positivity) h _).trans
    (pow_le_of_le_one (by norm_num) (by norm_num) Fintype.card_pos.ne')

end OAI.NumberTheory.Langlands.WeightMonodromy.Cover
