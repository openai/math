module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Window

/-!
## Collision

Two distinct tracks have low prediction error measured with the root
valuation, so are close in the isolated window. But for a fresh index,
local distance is a copy of original distance (in L¹).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

private lemma two {ι : Type*} [Fintype ι] [Nonempty ι]
    (b x : ι → ℝ) (nn : ∀ i, 0 ≤ b i) (total : ∑ i, b i = 1) (small : ∀ i, b i ≤ 1/2)
    (pos : ∀ i, 0 ≤ x i) {e} (he : 0 < e) (h : ∑ i, b i * x i ≤ e) :
    ∃ i j, i ≠ j ∧ x i ≤ 3*e ∧ x j ≤ 3*e := by
  classical
  have get j : ∃ i, i ≠ j ∧ x i ≤ 3*e := by
    by_contra! ht
    have g : ∀ i, b i * (3*e) - (if i = j then b j * (3*e) else 0) ≤ b i * x i := by
      intro i
      split
      · subst i; rw [sub_self]; exact mul_nonneg (nn _) (pos _)
      · rename_i ne
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (ht i ne).le (nn i)
    have k := (Finset.sum_le_sum fun i _ => g i).trans h
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)] at k
    linarith [mul_le_mul_of_nonneg_right (small j) he.le]
  obtain ⟨j,_,hj⟩ := get (Classical.ofNonempty)
  obtain ⟨i,ne,hi⟩ := get j
  exact ⟨i,j,ne,hi,hj⟩

namespace Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

lemma signal_fresh {I} (f : r.Early n I) (i j) :
    localErr (r.ν none) (r.signal n i) (r.signal n j) I =
      I.d (r.ν none) * d1 (D.probe (some i)) (D.probe (some j)) := by
  rw [← integral_dist_cut, ← integral_const_mul, localErr]
  simp_rw [dist_eq_d1]
  exact integral_congr_ae (Eventually.of_forall fun z => f.d1 none
    (D.probe_lives (some i) z) (D.probe_lives (some j) z))

include r in
theorem collision [Nonempty ι] :
    ∃ i j, i ≠ j ∧ dist (D.probe (some i)) (D.probe (some j)) ≤ 1 / p.P^6 := by
  obtain ⟨I,k,m,f,small,h⟩ := r.window
  have := p.P_pos
  obtain ⟨i,j,ne,hi,hj⟩ := two _ (r.err k I) (r.draw.post_nn I) (r.draw.post_sum I m)
    small (fun i => localErr_nn ..) (by positivity) h
  have e : d1 (D.probe (some i)) (D.probe (some j)) ≤ 6 * (1 / p.P^19) := by
    apply le_of_mul_le_mul_left _ m
    rw [mass, ← r.signal_fresh k f, ← r.mass I]
    apply (localErr_triangle _ _ (r.predictor k) _ _).trans
    rw [localErr_comm _ (r.signal k i)]
    exact (add_le_add hi hj).trans_eq (by ring)
  refine ⟨i,j,ne,(sq_le_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  apply (dist_sq_cap (D.probe_bound _) (D.probe_bound _)).trans
  rw [sub_neg_eq_add]
  apply (mul_le_mul_of_nonneg_left e (add_nonneg (M_pos p).le (M_pos p).le)).trans
  money

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
