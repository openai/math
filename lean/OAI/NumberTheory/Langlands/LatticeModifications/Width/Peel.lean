module

public import OAI.NumberTheory.Langlands.LatticeModifications.Width.Seed
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.MeasureTheory.Group.Integral

/-!
# Pads and peeling

A density maintained within a fixed fraction of our seed density in
the mixed-difference norm can have a small discrete summand exactly
peeled off (with a budget expense).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Width

open MeasureTheory Filter Topology
open Real (exp)
open scoped BigOperators

variable {ι : Type} [Fintype ι]

namespace Seed

variable (D : Seed ι)

abbrev rate (u : ι → ℝ) : ℝ := D.P * ‖u‖

def Near (r : ℝ) (g : (ι → ℝ) → ℝ) : Prop :=
  Good D.rate D.f (g - D.f) (r/2)

lemma near_self : D.Near 0 D.f := by unfold Near; simpa using Good.zero D.rate D.f

/-- A density near the seed. -/
structure Pad (r : ℝ) where
  g : (ι → ℝ) → ℝ
  near : D.Near r g
  le : r ≤ 1
  mass : (∫ x, g x) = 1

def base : D.Pad 0 := ⟨_, D.near_self, zero_le_one, D.mass⟩

lemma nonneg : ∀ x, 0 ≤ D.f x := D.kernel.nonneg

lemma bound (x) :
    D.f x ≤ (1+‖x‖)*exp (D.c*√‖x‖)*D.f x :=
  le_mul_of_one_le_left (D.nonneg _)
    (one_le_mul_of_one_le_of_one_le (by simp)
      (Real.one_le_exp (mul_nonneg D.c_pos.le (Real.sqrt_nonneg _))))


lemma rate_zero : Tendsto D.rate (𝓝 0) (𝓝 0) := by
  simpa only [mul_zero] using tendsto_norm_zero.const_mul D.P

lemma integrable : Integrable D.f := by
  have hc := D.kernel.good.continuous D.kernel.price D.rate_zero
  refine D.tail.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (D.nonneg _)]
  exact D.bound x

variable {D} {g : (ι → ℝ) → ℝ} {r : ℝ}

lemma Near.good (h : D.Near r g) (hr : r ≤ 1) : Good D.rate D.f g 2 := by
  unfold Near at h
  simpa only [Pi.sub_apply, sub_add_cancel] using
    (h.add D.kernel.good).mono D.kernel.toWeight (by linarith : r/2 + 1 ≤ 2)

lemma Near.integrable (h : D.Near r g) (hr : r ≤ 1) : Integrable g := by
  have hg := h.good hr
  exact (D.integrable.const_mul 2).mono'
    (hg.continuous D.kernel.price D.rate_zero).aestronglyMeasurable
    (Eventually.of_forall fun x => hg.eval x)

namespace Pad

variable (μ : D.Pad r)

include μ in
lemma spent_nonneg : 0 ≤ r := by
  have h := μ.near
  unfold Near at h
  linarith [h.nonneg]

lemma nonneg (x) : 0 ≤ μ.g x := by
  have h := μ.near
  unfold Near at h
  have := (abs_le.mp (h.eval x)).1
  rw [Pi.sub_apply] at this
  nlinarith [D.nonneg x, μ.le]


lemma good : Good D.rate D.f μ.g 2 := μ.near.good μ.le

lemma le_twice (x) : μ.g x ≤ 2 * D.f x :=
  (le_abs_self _).trans (μ.good.eval x)

lemma integrable : Integrable μ.g := μ.near.integrable μ.le

lemma delta_est (x z : ι → ℝ) :
    |μ.g (x + z) - μ.g x| ≤ 2 * bill (D.rate z) * D.f x :=
  (μ.good.step D.kernel.price z).eval x

end Pad
end Seed

variable {V : Type} [Fintype V]

lemma integral_expect {X : Type} [MeasurableSpace X] {m : Measure X} {f : V → X → ℝ}
    (hf : ∀ i, Integrable (f i) m) :
    ∫ x, 𝔼 i, f i x ∂m = 𝔼 i, ∫ x, f i x ∂m := by
  simp only [Finset.expect_eq_sum_div_card, integral_div]
  rw [integral_finsetSum _ (fun i _ => hf i)]

lemma Good.expect {G : Type} [AddCommGroup G] {p w : G → ℝ} {a : V → ℝ} {f : V → G → ℝ}
    (hf : ∀ i, Good p w (f i) (a i)) :
    Good p w (fun x => 𝔼 i, f i x) (𝔼 i, a i) := by
  classical
  have h (s : Finset V) : Good p w (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact zero ..
    | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  simpa only [abs_inv, Nat.abs_cast] using
    (h Finset.univ).const_mul (((Finset.univ : Finset V).card : ℝ)⁻¹)

namespace Seed

variable [Nonempty V]
variable {D : Seed ι} {r s : ℝ}

/-- Peel a discrete summand. -/
theorem peel (μ : D.Pad r) (u : V → ι → ℝ) (hrs : r+s ≤ 1)
    (small : 𝔼 i, bill (D.rate (u i)) ≤ s/4) :
    ∃ ν : D.Pad (r+s), ∀ x, 𝔼 i, ν.g (x - u i) = μ.g x := by
  let B := 𝔼 i, bill (D.rate (u i))
  have B0 : 0 ≤ B := Finset.expect_nonneg fun i _ => bill_nonneg (D.kernel.price _)
  change B ≤ _ at small
  let T (f : (ι → ℝ) → ℝ) (x : ι → ℝ) := 𝔼 i, delta (-u i) f x
  have hT {f a} (hf : Good D.rate D.f f a) : Good D.rate D.f (T f) (a * B) := by
    unfold T B
    rw [Finset.mul_expect]
    apply Good.expect
    intro i
    simpa only [rate, norm_neg] using hf.step D.kernel.price (-u i)
  let G (f : (ι → ℝ) → ℝ) := μ.g - T f
  have next {f} (hf : D.Near (r+s) f) : D.Near (r+s) (G f) := by
    have h : D.Near r μ.g := μ.near
    unfold Near at h ⊢
    have he : G f - D.f = (fun x => (μ.g - D.f) x - T f x) :=
      funext fun x => sub_right_comm ..
    rw [he]
    exact (h.sub (hT (hf.good hrs))).mono D.kernel.toWeight (by linarith)
  let F (n : ℕ) := G^[n] D.f
  have fs (n) : F (n+1) = G (F n) := Function.iterate_succ_apply' ..
  have near (n) : D.Near (r+s) (F n) := by
    induction n with
    | zero =>
      have h := D.near_self
      unfold Near at h ⊢
      exact h.mono D.kernel.toWeight (by linarith [μ.spent_nonneg])
    | succ n ih => rw [fs]; exact next ih
  have diff (n) : Good D.rate D.f (F (n+1) - F n) (B^n) := by
    have he (g f) : G g - G f = 0 - T (g-f) := by
      have lin : T (g-f) = T g - T f := by
        have de (z x) : delta z (g-f) x = delta z g x - delta z f x := by
          simp only [delta, Pi.sub_apply]; ring
        ext
        simp only [Pi.sub_apply, T, de, Finset.expect_sub_distrib]
      rw [lin]; unfold G; abel
    induction n with
    | zero =>
      have h := near 1
      unfold Near at h
      exact h.mono D.kernel.toWeight (by rw [pow_zero]; linarith)
    | succ n ih =>
      conv => arg 3; rhs; rw [fs]
      rw [fs, he, pow_succ]
      simpa only [zero_add] using! (Good.zero ..).sub (hT ih)
  have tex (x) : ∃ y, Tendsto (fun n => F n x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    refine cauchySeq_of_le_geometric B (D.f x) (by linarith [μ.spent_nonneg]) ?_
    intro n
    rw [dist_comm, Real.dist_eq, mul_comm]
    exact (diff n).eval x
  choose f tex using tex
  have nf : D.Near (r+s) f :=
    Good.of_tendsto (l := atTop) (F := fun n => F n - D.f) near
      (fun x => (tex x).sub_const _)
  have id (x) : 𝔼 i, f (x + -u i) = μ.g x := by
    have tl : Tendsto (fun n => F (n+1) x) atTop (𝓝 (G f x)) := by
      simp only [fs, G, T, Pi.sub_apply, Finset.expect_eq_sum_div_card, delta]
      exact tendsto_const_nhds.sub ((tendsto_finsetSum _ (fun i _ =>
        (tex _).sub (tex _))).div_const _)
    have he : f x = G f x := tendsto_nhds_unique ((tex x).comp (tendsto_add_atTop_nat 1)) tl
    simp only [G, T, Pi.sub_apply, delta, Finset.expect_sub_distrib, Fintype.expect_const] at he
    linarith only [he]
  have mass : (∫ x, f x) = 1 := by
    calc
      _ = 𝔼 i, ∫ x, f (x + -u i) := by
        simp only [integral_add_right_eq_self, Fintype.expect_const]
      _ = ∫ x, μ.g x := by
        rw [← integral_expect fun i => (nf.integrable hrs).comp_add_right (-u i)]
        simp only [id]
      _ = _ := μ.mass
  refine ⟨⟨f,nf,hrs,mass⟩, fun x => ?_⟩
  simp only [sub_eq_add_neg]
  exact id x

end Seed

/-- Lipschitz tests, using scalar inequality form for convenience. -/
structure Test (K : ℝ) (φ : (ι → ℝ) → ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ x y, φ x - φ y ≤ K * ‖x - y‖

namespace Test

variable {φ : (ι → ℝ) → ℝ} {K : ℝ} (h : Test K φ)
include h

lemma abs_le (x y) : |φ x - φ y| ≤ K * ‖x - y‖ :=
  abs_sub_le_iff.mpr ⟨h.bound _ _, norm_sub_rev y x ▸ h.bound _ _⟩

lemma growth (x) : |φ x| ≤ (K + |φ 0|) * (1 + ‖x‖) := by
  have hb := h.abs_le x 0
  rw [sub_zero] at hb
  calc
    _ ≤ |φ x - φ 0| + |φ 0| := by simpa only [sub_add_cancel] using abs_add_le (φ x - φ 0) (φ 0)
    _ ≤ _ := by nlinarith [h.nonneg, mul_nonneg (abs_nonneg (φ 0)) (norm_nonneg x)]

lemma continuous : Continuous φ := by
  apply LipschitzWith.continuous (K := ⟨K,h.nonneg⟩)
  exact LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm]
    exact h.abs_le _ _

lemma add_right (z) : Test K (fun x => φ (x+z)) :=
  ⟨h.nonneg, fun x y => by simpa only [add_sub_add_right_eq_sub] using h.bound (x+z) (y+z)⟩

lemma add_left (z) : Test K (fun x => φ (z+x)) := by
  simpa only [add_comm z] using h.add_right z

end Test

lemma test_norm : Test 1 (fun x : ι → ℝ => ‖x‖) :=
  ⟨zero_le_one, fun x y => by rw [one_mul]; exact norm_sub_norm_le x y⟩

namespace Seed

def env (D : Seed ι) (x : ι → ℝ) :=
  2 * ((1 + ‖x‖) * exp (D.c * √‖x‖) * D.f x)

lemma env_integrable (D : Seed ι) : Integrable D.env := D.tail.const_mul 2

def M (D : Seed ι) := ∫ x, D.env x

def tvK (D : Seed ι) := D.P * 2 * exp 1

lemma tvK_pos (D : Seed ι) : 0 < D.tvK :=
  mul_pos (mul_pos D.P_pos (by norm_num)) (Real.exp_pos 1)

namespace Pad

variable {D : Seed ι} {r : ℝ} (μ : D.Pad r)
  {φ : (ι → ℝ) → ℝ} {K : ℝ}

def test (φ : (ι → ℝ) → ℝ) := ∫ x, φ x * μ.g x

lemma le_env (x) : (1 + ‖x‖) * μ.g x ≤ D.env x := by
  calc
    _ ≤ (1 + ‖x‖) * exp (D.c * √‖x‖) * (2 * D.f x) := by
      apply mul_le_mul _ (μ.le_twice x) (μ.nonneg x) (by positivity)
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (mul_nonneg D.c_pos.le (Real.sqrt_nonneg _)))
    _ = _ := by unfold env; ring

lemma continuous : Continuous μ.g := μ.good.continuous D.kernel.price D.rate_zero

lemma integrable_test (h : Test K φ) : Integrable (fun x => φ x * μ.g x) := by
  apply (D.env_integrable.const_mul (K + |φ 0|)).mono'
    (h.continuous.mul μ.continuous).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (μ.nonneg x)]
  apply (mul_le_mul_of_nonneg_right (h.growth x) (μ.nonneg x)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (μ.le_env x) (add_nonneg h.nonneg (abs_nonneg _))

lemma test_norm_le : μ.test (‖·‖) ≤ D.M :=
  integral_mono (μ.integrable_test test_norm) D.env_integrable fun x =>
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (μ.nonneg x)) (μ.le_env x)

lemma integrable_translate (h : Test K φ) (z) :
    Integrable (fun x => φ x * μ.g (x - z)) := by
  simpa only [← sub_eq_add_neg, sub_add_cancel] using
    (μ.integrable_test (h.add_right z)).comp_add_right (-z)

lemma integral_translate (φ : (ι → ℝ) → ℝ) (z) :
    ∫ x, φ x * μ.g (x - z) = μ.test (fun x => φ (x+z)) := by
  rw [← integral_add_right_eq_self (fun x => φ x * μ.g (x - z)) z]
  simp only [add_sub_cancel_right, test]

lemma tv (h : Test K φ) (z) {b : ℝ} (small : ∀ x, |φ x| ≤ b) :
    |μ.test (fun x => φ (x+z)) - μ.test φ| ≤ b * D.tvK * ‖z‖ := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (small 0)
  have hp : 0 ≤ D.P := D.P_pos.le
  rcases le_total (D.P * ‖z‖) 1 with hz|hz
  · rw [← μ.integral_translate, test, ← integral_sub (μ.integrable_translate h z)
      (μ.integrable_test h)]
    apply abs_integral_le_integral_abs.trans
    refine le_trans (integral_mono
      ((μ.integrable_translate h z).sub (μ.integrable_test h)).abs
      (D.integrable.const_mul (b * D.tvK * ‖z‖)) ?_) ?_
    swap
    · rw [integral_const_mul, D.mass, mul_one]
    · intro x
      simp only [← mul_sub, abs_mul]
      refine (mul_le_mul (small x) (μ.delta_est x (-z)) (abs_nonneg _) hb).trans ?_
      simp only [bill, rate, norm_neg]
      apply le_trans (b := b * (2 * (D.P * ‖z‖ * exp 1) * D.f x))
      · have := D.nonneg x; gcongr
      · unfold tvK; exact le_of_eq (by ring)
  · rw [test, test, ← integral_sub (μ.integrable_test (h.add_right z)) (μ.integrable_test h)]
    apply abs_integral_le_integral_abs.trans
    refine le_trans (integral_mono ((μ.integrable_test (h.add_right z)).sub
      (μ.integrable_test h)).abs (μ.integrable.const_mul (b*2)) ?_) ?_
    swap
    · rw [integral_const_mul, μ.mass, mul_one]
      have : 1 ≤ exp 1 * (D.P * ‖z‖) := one_le_mul_of_one_le_of_one_le (by simp) hz
      unfold tvK; nlinarith
    · intro x
      simp only [← sub_mul, abs_mul, abs_of_nonneg (μ.nonneg x)]
      gcongr
      · exact μ.nonneg x
      · exact (abs_sub ..).trans (by linarith [small x, small (x+z)])

lemma test_sub_const (h : Test K φ) (c : ℝ) :
    μ.test (fun x => φ x - c) = μ.test φ - c := by
  simp only [test, sub_mul]
  rw [integral_sub (μ.integrable_test h) (μ.integrable.const_mul _),
    integral_const_mul, μ.mass, mul_one]

lemma tv_osc (h : Test K φ) (z) {b : ℝ} (small : ∀ x, |φ x - φ 0| ≤ b) :
    |μ.test (fun x => φ (x+z)) - μ.test φ| ≤ b * D.tvK * ‖z‖ := by
  have h' : Test K (fun x => φ x - φ 0) :=
    ⟨h.nonneg, fun x y => by simpa using h.bound x y⟩
  have := μ.tv h' z small
  rwa [μ.test_sub_const (h.add_right z), μ.test_sub_const h,
    sub_sub_sub_cancel_right] at this

lemma peeled {s : ℝ} (ν : D.Pad s) (u : V → ι → ℝ)
    (eq : ∀ x, 𝔼 i, ν.g (x - u i) = μ.g x) (h : Test K φ) :
    μ.test φ = 𝔼 i, ν.test (fun x => φ (u i + x)) := by
  calc
    _ = ∫ x, 𝔼 i, φ x * ν.g (x - u i) := by simp only [←Finset.mul_expect, eq, test]
    _ = _ := by
      rw [integral_expect fun i => ν.integrable_translate h _]
      simp only [ν.integral_translate, add_comm (u _)]

end Pad
end Seed
end OAI.NumberTheory.Langlands.LatticeModifications.Width
