module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Profit
import OAI.NumberTheory.Langlands.HeightInvariance
import OAI.NumberTheory.Langlands.Tensor.HeightProof.Value

import OAI.NumberTheory.Langlands.PlacesBasic

/-! Reduction to ruling out a profitable tile (nontrivial ambient). -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

open Filter

variable {X α K : Type} [Field K] [NumberField K] {H : Price X K}
  [Finite α]

private theorem enlarge (s : Finset (Place K)) (t : α → K) :
    ∃ S : Stage K, s ⊆ S.places ∧ ∀ v ∉ S.places, v.logF t = 0 := by
  have e := (Place.eventually_abv_eq_one (show (2:K) ≠ 0 by norm_num)).and
    (Place.eventually_logF_eq_zero t)
  let b := (eventually_cofinite.mp e).toFinset
  let arch := Finset.univ.image (Place.infinite (K := K))
  let u := s ∪ (arch ∪ b)
  have k (v) (hv : v ∉ u) : v.abv 2 = 1 ∧ v.logF t = 0 := by
    have : v ∉ b := fun h => hv (by simp [u,h])
    simpa [b] using this
  exact ⟨⟨u,by simp [u,arch],fun _ h => (k _ h).1⟩, Finset.subset_union_left,
    fun _ h => (k _ h).2⟩

private theorem power_eq {t : α → K} (ht : t ≠ 0) (n : ℕ) (v : Place K) :
    v.tariff.vec (tpow t n) = ↑(n * v.logF t) := by
  rw [Tariff.vec_pow,v.tariff_vec ht,← WithBot.coe_natCast,← WithBot.coe_mul]

variable [Nonempty X]

theorem height_of_no_tile (law : H.Law .trivial)
    (nt : ∀ S, ¬ Nonempty (Tile S H)) : H.HeightBound := by
  intro α _ A t ht s a d hd fre
  obtain ⟨S,sub,out⟩ := enlarge s t
  let b (v) := if v ∈ s then a v else v.logF t
  have nn := weight_nonneg law S (nt _) A ht (fun _ h => (out _ h).le) b hd
    (fre.mono fun n hn v _ => by
      by_cases hv : v ∈ s
      · rw [show b v = a v from ite_eq_left hv]
        exact hn v hv
      · exact ⟨0,by rw [law.bot_iff.mpr rfl]; exact bot_le,by simp [b,hv,power_eq ht]⟩)
  rw [height, finsum_eq_sum_of_support_subset _ (s := S.places)]
  · calc
      _ = ∑ v ∈ s, v.weight * (v.logF t - b v) :=
        Finset.sum_congr rfl fun v hv => by simp [b,hv]
      _ = ∑ v ∈ S.places, v.weight * (v.logF t - b v) :=
        Finset.sum_subset sub fun _ _ h => by simp [b,h]
      _ ≤ _ := by simpa [mul_sub,Finset.sum_sub_distrib]
  · intro v hv
    contrapose! hv
    simp [out v hv]

theorem height_subsingleton [Subsingleton X] (law : H.Law .trivial) :
    H.HeightBound := by
  intro α _ A t ht s a d hd fre
  let x : X := Classical.ofNonempty
  have gap (y) : H.gap .trivial x y = 0 := Subsingleton.elim x y ▸ law.gap_self x
  have ht0 : H.eval A t = 0 := le_antisymm
    (by simpa [gap,Tariff.vec_trivial ht] using law.eval_le_vec A x t)
    (by simpa [gap,Tariff.vec_trivial ht] using law.vec_le_eval A x t)
  obtain ⟨n,hn,hn'⟩ := (fre.and_eventually (eventually_gt_atTop 0)).exists
  have np : (0:ℝ) < n := by exact_mod_cast hn'
  refine le_trans (Finset.sum_nonpos (fun v hv => ?_)) (height_nonneg _)
  obtain ⟨z,hz,hc⟩ := hn v hv
  have : z = 0 := by
    by_contra ne
    rw [ht0,eval_eq law ne,WithBot.coe_le_coe] at hz
    change _ ≤ n*(0-d) at hz
    linarith [value_nonneg law (Test.mk (A.pow n) z), mul_pos np hd]
  rw [this,sub_zero,power_eq ht,WithBot.coe_le_coe] at hc
  exact mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le (sub_nonpos.mpr
    (le_of_mul_le_mul_left hc np))

end OAI.NumberTheory.Langlands.Tensor.HeightProof
