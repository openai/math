module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Powers

/-!
## Cheap splitting at the geometric mean
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma ratio_geom (hu : 0 < u) (ht : 0 < t) {a b A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 < A) (hB : 0 < B) :
    min (a ^ u⁻¹ / A ^ u⁻¹) (b / B) ≤
      (a * b ^ t) ^ (u+t)⁻¹ / (A * B ^ t) ^ (u+t)⁻¹ := by
  rw [← Real.div_rpow ha hA.le, ← Real.div_rpow (by positivity) (by positivity),
    mul_div_mul_comm, ← Real.div_rpow hb hB.le]
  let m := min ((a/A) ^ u⁻¹) (b/B)
  have hm : 0 ≤ m := by unfold m; positivity
  calc
    _ = (m ^ (u+t)) ^ (u+t)⁻¹ :=
        (Real.rpow_rpow_inv hm (by positivity)).symm
    _ ≤ _ := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [Real.rpow_add_of_nonneg hm hu.le ht.le]
        refine mul_le_mul ?_ (Real.rpow_le_rpow hm (min_le_right ..) ht.le)
          (by positivity) (by positivity)
        exact (Real.rpow_le_rpow hm (min_le_left ..) hu.le).trans
          (Real.rpow_inv_rpow (by positivity) hu.ne').le

variable [Fintype X] [Nonempty X]

lemma cold_sum (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s) [Fintype I] (x : I → X → K) :
    cold v LX (∑ i, x i) ^ (v.overhead s)⁻¹ ≤ ∑ i, cold v LX (x i) ^ (v.overhead s)⁻¹ := by
  unfold cold
  rw [show K.subtype ∘ ∑ i, x i = ∑ i, K.subtype ∘ x i from by ext; simp]
  exact v.sum_le hL _ hu

lemma split_some (v : Profile) (c : LocalIndex K) (L : Layout Plane X) (hu : 0 < u) (ht : 0 < t)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (x : X → K) :
    let r := cost v c t L x ^ (u+t)⁻¹ / (A * B ^ t) ^ (u+t)⁻¹
    ∃ y, cold v L (x-y) ^ u⁻¹ / A ^ u⁻¹ ≤ r ∧ obs c y / B ≤ r := by
  intro r
  have hr : 0 ≤ r := div_nonneg (Real.rpow_nonneg (cost_nn ..) _) (by positivity)
  rcases min_le_iff.mp (ratio_geom hu ht (cold_nn v L x) (obs_nn c x) hA hB) with hl | hh
  · refine ⟨0, ?_, ?_⟩
    · rw [sub_zero]; exact hl
    · simpa using hr
  · exact ⟨x, by simpa [Real.zero_rpow (inv_pos.mpr hu).ne'] using hr, hh⟩

lemma split_env [NumberField K] (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s) (ht : 0 < t)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {x : X → K}
    (h : Envelope.val v c t (v.overhead s + t) LX x < (A * B ^ t) ^ (v.overhead s + t)⁻¹) :
    ∃ y, cold v LX (x-y) ≤ A ∧ obs c y ≤ B := by
  obtain ⟨_,⟨J,_,z,rfl,rfl⟩,_,hz⟩ := (Envelope.glb ..).exists_between h
  choose y hc ho using fun j => split_some v c LX hu ht hA hB (z j)
  refine ⟨∑ j, y j, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    apply (Real.rpow_le_rpow_iff (cold_nn ..) hA.le (inv_pos.mpr hu)).mp
    refine (cold_sum hL hu _).trans ?_
    rw [← div_le_one (by positivity), Finset.sum_div]
    refine (Finset.sum_le_sum fun j _ => hc j).trans ?_
    rw [← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hz.le
  · refine (obs_sum c y).trans ?_
    rw [← div_le_one hB, Finset.sum_div]
    refine (Finset.sum_le_sum fun j _ => ho j).trans ?_
    rw [← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hz.le

lemma PowerGrowth.split [NumberField K] {P : LocalPrice v c t} {x : X → K}
    (h : PowerGrowth P (v.overhead s + t) LX x) (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s)
    {a b : ℝ} (hab : P.log LX x < a + b*t) :
    ∀ᶠ n : ℕ in atTop, ∃ y,
      cold v (LX.pow n) (tpow x n - y) ≤ Real.exp (n*a) ∧ obs c y ≤ Real.exp (n*b) := by
  filter_upwards [h _ hab] with n hn
  refine split_env ((LX.supp_pow _).trans hL) hu P.tpos (Real.exp_pos _) (Real.exp_pos _) ?_
  rwa [← Real.exp_mul, ← Real.exp_add, mul_assoc, ← mul_add]

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
