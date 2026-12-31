module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.MatrixCost

/-!
# Quadratic cost from a left-invariant kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open MeasureTheory

variable {G : Type*} [Group G]

structure GraphKernel (k : G → ℝ) : Prop where
  nonneg (g : G) : 0 ≤ k g
  inv (g : G) : k g⁻¹ = k g
  one : k 1 = 0

variable [Fintype G]

def graphQuad (k : G → ℝ) (a : G → ℝ) : ℝ :=
  (∑ g, ∑ h, a g * a h * k (g⁻¹ * h)) / 2

def graphRow (k : G → ℝ) (g : G) (a : G → ℝ) : ℝ :=
  ∑ h, a h * k (g⁻¹ * h)

lemma graphQuad_eq (k : G → ℝ) (a : G → ℝ) :
    graphQuad k a = (∑ g, a g * graphRow k g a) / 2 := by
  simp [graphQuad, graphRow, Finset.mul_sum, mul_assoc]

lemma graphRow_const (k : G → ℝ) (g : G) (a : ℝ) :
    graphRow k g (fun _ => a) = a * ∑ h, k h := by
  rw [graphRow, ← Finset.mul_sum]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft g⁻¹) k)

lemma graphQuad_const (k : G → ℝ) (a : ℝ) :
    graphQuad k (fun _ => a) = Nat.card G * a^2 * (∑ h, k h) / 2 := by
  simp [graphQuad_eq, graphRow_const, Nat.card_eq_fintype_card]
  ring

lemma graphQuad_zero (k : G → ℝ) : graphQuad k 0 = 0 := by simp [graphQuad]

lemma graphQuad_smul (k : G → ℝ) (t : ℝ) (a : G → ℝ) :
    graphQuad k (t • a) = t^2 * graphQuad k a := by
  simp only [graphQuad, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma continuous_graphQuad (k : G → ℝ) : Continuous (graphQuad k) := by
  unfold graphQuad
  fun_prop

lemma graphQuad_matrix {f : (G → ℝ) → ℝ} {k c : G → ℝ} {r : ℝ}
    (h : ∀ a ∈ Set.Icc 0 c, f a = r * graphQuad k a) : MatrixCost f c 0 := by
  refine ⟨fun g g' => r * k (g⁻¹ * g') / 2, fun a ha => ?_⟩
  rw [h a ha,graphQuad,mc,zero_mul,zero_add,← mul_div_assoc]
  simp only [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace GraphKernel

variable {k : G → ℝ} (hk : GraphKernel k)

include hk

omit [Fintype G] in
lemma comm (g h : G) : k (g⁻¹ * h) = k (h⁻¹ * g) := by
  rw [← hk.inv, mul_inv_rev, inv_inv]

lemma row_mono (g) : Monotone (graphRow k g) :=
  fun _ _ h => Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (h _) (hk.nonneg _)

lemma quad_nonneg {a : G → ℝ} (ha : 0 ≤ a) : 0 ≤ graphQuad k a :=
  div_nonneg (Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun h _ =>
    mul_nonneg (mul_nonneg (ha g) (ha h)) (hk.nonneg _)) (by norm_num)

lemma row_congr {a b : G → ℝ} {g : G} (h : ∀ i, i ≠ g → a i = b i) :
    graphRow k g a = graphRow k g b := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = g
  · simp [hi,hk.one]
  · rw [h i hi]

lemma row_symm (a b : G → ℝ) :
    ∑ g, a g * graphRow k g b = ∑ g, b g * graphRow k g a := by
  simp only [graphRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [hk.comm, mul_left_comm]

lemma quad_diff (a b : G → ℝ) :
    graphQuad k b - graphQuad k a =
      (∑ g, (b g - a g) * (graphRow k g a + graphRow k g b)) / 2 := by
  simp only [graphQuad_eq, sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hk.row_symm a b]
  ring

lemma quad_change {a b : G → ℝ} {g : G} (h : ∀ i, i ≠ g → a i = b i) :
    graphQuad k b - graphQuad k a = (b g - a g) * graphRow k g a := by
  rw [hk.quad_diff, Finset.sum_eq_single_of_mem g (Finset.mem_univ _),
    ← hk.row_congr h]
  · ring
  · exact fun i _ hi => by rw [h i hi, sub_self, zero_mul]

lemma quad_single {a : G → ℝ} {g : G} (h : ∀ i, i ≠ g → a i = 0) :
    graphQuad k a = 0 := by
  have hd := hk.quad_change (a := 0) (b := a) (fun i hi => (h i hi).symm)
  simpa [graphQuad_zero,graphRow] using hd

end GraphKernel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : Ω → G → ℝ}

omit [Fintype G] in
lemma graphKernel_integral (hk : ∀ x, GraphKernel (k x)) :
    GraphKernel (fun g => ∫ x, k x g ∂μ) where
  nonneg g := integral_nonneg (fun x => (hk x).nonneg _)
  inv g := by simp only [fun x => (hk x).inv g]
  one := by simp [fun x => (hk x).one]

lemma graphQuad_integral (hk : ∀ g, Integrable (fun x => k x g) μ) (a : G → ℝ) :
    graphQuad (fun g => ∫ x, k x g ∂μ) a = ∫ x, graphQuad (k x) a ∂μ := by
  simp only [graphQuad]
  rw [integral_div, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    exact fun _ _ => (hk _).const_mul _
  · exact fun _ _ => integrable_finsetSum _ fun _ _ => (hk _).const_mul _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
