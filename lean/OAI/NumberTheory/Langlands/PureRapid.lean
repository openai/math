module

public import OAI.NumberTheory.Langlands.PureSB
public import OAI.NumberTheory.Langlands.Adele.Rapid
import OAI.NumberTheory.Langlands.HeightSum
import OAI.NumberTheory.Langlands.RestrictedProduct.Boxes
import Mathlib.Analysis.Normed.Group.FunctionSeries
import OAI.NumberTheory.Langlands.LocalFieldReal
import OAI.NumberTheory.Langlands.UltraSB
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Rapid decay of pure tensors
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open Adele

variable {ι : Type} [Fintype ι]

private theorem local_rapid {k : Type} [NontriviallyNormedField k] [LocalFld k]
    {f : (ι → k) → ℂ} (hf : IsLocalSB f) (d : ℕ) :
    ∃ C, 0 < C ∧ ∀ x, ‖f x‖ * max 1 ‖x‖ ^ d ≤ C := by
  rcases LocalFld.dichotomy k with h | h
  · let := archAlgebra k
    have := LocalFld.finiteDimensional ℝ k
    obtain ⟨φ, rfl⟩ := isLocalSB_iff_of_real.mp hf
    obtain ⟨C, hC, h⟩ := φ.decay d 0
    obtain ⟨D, hD, h'⟩ := φ.decay 0 0
    refine ⟨max C D, by positivity, fun x => ?_⟩
    rw [mul_comm]
    rcases le_total 1 ‖x‖ with hx | hx
    · refine le_max_of_le_left ?_
      simpa [max_eq_right hx] using h x
    · refine le_max_of_le_right ?_
      simpa [max_eq_left hx] using h' x
  · have hc : Continuous (fun x => ‖f x‖ * max 1 ‖x‖ ^ d) :=
      hf.continuous.norm.mul (by fun_prop)
    obtain ⟨C, hC⟩ := (hf.compactSupport.image hc).bddAbove
    refine ⟨max C 1, by positivity, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact le_max_of_le_left (hC ⟨x, hx, rfl⟩)
    · simp [image_eq_zero_of_notMem_tsupport hx]

theorem IsPureSB.rapid {f : (v : Place K) → (ι → v.Comp) → ℂ}
    (hf : IsPureSB f) : Rapid (tensor f) := by
  intro d
  have he : ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.ring, ‖x‖ ≤ 1 :=
    Place.eventually_iff_finite.mpr (Eventually.of_forall fun v _ h => h)
  obtain ⟨S, hS⟩ := RestrictedProduct.exists_finset_of_cofinite (hf.standard.and he)
  choose C hC hh using fun v => local_rapid (hf.isLocalSB v) (absDegree v.Comp * d)
  have hp : 0 < ∏ v ∈ S, C v := Finset.prod_pos fun v _ => hC v
  refine ⟨_, hp, fun x => ?_⟩
  by_cases hx : tensor f x = 0
  · simpa [hx] using hp.le
  have hout v (hv : v ∉ S) : f v (vec v x) = 1 ∧ vecSize (vec v x) = 1 := by
    obtain ⟨hf', hr⟩ := hS v hv
    have hv' : vec v x ∈ {x | ∀ i, x i ∈ v.ring} := by
      by_contra hn
      exact hx (tprod_of_exists_eq_zero
        ⟨v, by rw [hf', Set.indicator_of_notMem hn]⟩)
    refine ⟨by rw [hf', Set.indicator_of_mem hv', Pi.one_apply],
      vecSize_eq_of_le_one (fun i => hr _ (hv' i))⟩
  rw [tensor, tprod_eq_prod (s := S) (fun v hv => (hout v hv).1), norm_prod,
    (placeProd_vecHeight x).eq_prod (s := S) (fun v hv => (hout v hv).2),
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun v _ => by unfold vecSize; positivity) (fun v _ => ?_)
  rw [← pow_mul, vecSize_eq_norm]
  exact hh v (vec v x)

namespace Adele

private theorem exists_vecHeight_sub :
    ∃ C, 0 < C ∧ ∀ x y : ι → Adele K,
      vecHeight (x - y) ≤ C * vecHeight x * vecHeight y := by
  classical
  let c (v : Place K) : ℝ := if IsUltrametricDist v.Comp then 1 else 2
  have hc v : 1 ≤ c v := by unfold c; split <;> norm_num
  have hp : PlaceProd c (∏ᶠ v, c v ^ absDegree v.Comp) :=
    ⟨fun v => zero_le_one.trans (hc v), Place.eventually_iff_finite.mpr
      (Eventually.of_forall fun v => ite_eq_left (by infer_instance)), rfl⟩
  refine ⟨_, zero_lt_one.trans_le (hp.one_le hc), fun x y =>
    (placeProd_vecHeight _).le
      ((hp.mul (placeProd_vecHeight x)).mul (placeProd_vecHeight y)) (fun v => ?_)⟩
  let a := vecSize (vec v x)
  let b := vecSize (vec v y)
  have ha : 1 ≤ a := one_le_vecSize _
  have hb : 1 ≤ b := one_le_vecSize _
  change _ ≤ c v * a * b
  rw [mul_assoc]
  refine vecSize_le _ (one_le_mul_of_one_le_of_one_le (hc v)
    (one_le_mul_of_one_le_of_one_le ha hb)) (fun i => ?_)
  have ha' : ‖x i v‖ ≤ a * b :=
    (norm_le_vecSize (vec v x) i).trans (le_mul_of_one_le_right (zero_le_one.trans ha) hb)
  have hb' : ‖y i v‖ ≤ a * b :=
    (norm_le_vecSize (vec v y) i).trans (le_mul_of_one_le_left (zero_le_one.trans hb) ha)
  change ‖x i v - y i v‖ ≤ _
  unfold c
  split
  · rw [one_mul]
    refine le_trans ?_ (max_le ha' hb')
    simpa [dist_eq_norm] using IsUltrametricDist.dist_triangle_max (x i v) 0 (y i v)
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ha' hb')

variable {f : (ι → Adele K) → ℂ}

theorem Rapid.summable_diagonal (hf : Rapid f) :
    Summable (fun a : ι → K => f (algebraMap K _ ∘ a)) := by
  obtain ⟨d, hd⟩ := exists_summable_vecHeight K ι
  obtain ⟨C, -, h⟩ := hf d
  exact (hd.mul_left C).of_norm_bounded fun _ =>
    (le_mul_inv_iff₀ (pow_pos (vecHeight_pos _) _)).mpr (h _)

theorem Rapid.continuous_periodize (hf : Rapid f) (hc : Continuous f) :
    Continuous (fun x => ∑' a : ι → K, f (algebraMap K _ ∘ a + x)) := by
  obtain ⟨C, hC, hsub⟩ := exists_vecHeight_sub (ι := ι) (K := K)
  obtain ⟨d, hd⟩ := exists_summable_vecHeight K ι
  obtain ⟨B, -, hB⟩ := hf d
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨R, hR⟩ := exists_gt (vecHeight x)
  have hs : {y | vecHeight y < R} ∈ 𝓝 x :=
    (isOpen_lt continuous_vecHeight continuous_const).mem_nhds hR
  have := (vecHeight_pos x).trans hR
  refine ContinuousOn.continuousAt
    (continuousOn_tsum (fun _ => by fun_prop)
      (hd.mul_left (B * (C * R) ^ d)) (fun a y hy => ?_)) hs
  let z := algebraMap K (Adele K) ∘ a
  have hz : vecHeight z ≤ vecHeight (z + y) * (C * R) := by
    have h := hsub (z + y) y
    rw [add_sub_cancel_right, mul_comm C, mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_lt hy) hC.le)
      (vecHeight_pos _).le)
  refine (le_mul_inv_iff₀ (pow_pos (vecHeight_pos z) d)).mpr
    ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (vecHeight_pos _).le hz d) (norm_nonneg _)).trans ?_)
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB _) (by positivity)

end Adele
end OAI.NumberTheory.Langlands
