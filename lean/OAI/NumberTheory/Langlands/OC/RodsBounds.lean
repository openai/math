module

public import OAI.NumberTheory.Langlands.OC.Rods
import OAI.NumberTheory.Langlands.OC.TameBasic
import OAI.NumberTheory.Langlands.OC.Space.SpaceRank
import OAI.NumberTheory.Langlands.OC.MatExtra

/-!
Values of a narrow band of rods.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC



open Real

theorem reach_nonneg (w k x) : 0 ≤ reach w k x := by
  unfold reach
  split
  · exact le_rfl
  · exact le_max_right ..

theorem reach_le {w k x b} (hk : 0 < k) (hx : 0 ≤ x) (hb : 0 ≤ b) :
    reach w k x ≤ b ↔ x ≤ exp ((b-w)*k) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [reach, ite_eq_left rfl]
    exact iff_of_true hb (exp_pos _).le
  rw [reach, ite_eq_right h.ne', max_le_iff, and_iff_left hb,
    add_comm, ← le_sub_iff_add_le, div_le_iff₀ hk, log_le_iff_le_exp h]

theorem le_reach {w k x a} (hk : 0 < k) (hx : 0 ≤ x) (ha : 0 < a)
    (h : a ≤ reach w k x) :
    0 < x ∧ x⁻¹ ≤ exp ((w-a)*k) := by
  rcases hx.eq_or_lt with h0|h0
  · subst x
    rw [reach, ite_eq_left rfl] at h
    exact (ha.not_ge h).elim
  refine ⟨h0,?_⟩
  rw [← log_le_iff_le_exp (inv_pos.mpr h0), log_inv,
    neg_le, ← neg_mul, neg_sub, ← le_div_iff₀ hk, sub_le_iff_le_add']
  rw [reach, ite_eq_right h0.ne', le_max_iff] at h
  exact h.resolve_right ha.not_ge

namespace Rods

variable {s : Scale} {X : Space s} {R : Type} [NormedField R]

private theorem kp (i : s.ι) : (0 : ℝ) < s.K i := Nat.cast_pos.mpr (s.K_pos i)

def Low (d : Rods X R) (w a : ℝ) :=
  ∀ i x, a ≤ reach w (s.K i) ‖d i x‖

theorem Low.sub {d : Rods X R} {w a} (lo : Low d w a)
    (S : ∀ i, Set (X.basis i)) : Low (Rods.sub S d) w a :=
  fun i x => lo i x

theorem cost {d : Rods X R} {t}
    (h : ∀ i x, ‖d i x‖ ≤ exp (t * s.K i)) :
    (diag d).AtMost t := by
  intro r hr
  refine .of_forall (fun i y x => ?_)
  classical
  rw [diag_apply]
  split
  · exact (h i y).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr.le (kp i).le))
  rw [norm_zero]
  exact (exp_pos _).le

theorem cost_of_reach {d : Rods X R} {w b} (hb : 0 ≤ b)
    (h : ∀ i x, reach w (s.K i) ‖d i x‖ ≤ b) :
    (diag d).AtMost (b-w) :=
  cost fun i x => (reach_le (kp i) (norm_nonneg _) hb).mp (h i x)

theorem Low.inv {d : Rods X R} {w a} (lo : Low d w a) (ha : 0 < a) :
    (diag d⁻¹).AtMost (w-a) ∧ (diag d).seq (diag d⁻¹) = .id _ := by
  classical
  have h (i x) := le_reach (kp i) (norm_nonneg _) ha (lo i x)
  constructor
  · apply cost
    intro i x
    change ‖(d i x)⁻¹‖ ≤ _
    rw [norm_inv]
    exact (h i x).2
  · funext i
    rw [Mat.seq_apply, diag, diag, Matrix.diagonal_mul_diagonal, Mat.id_apply]
    simp [inv_mul_cancel₀ (norm_pos_iff.mp (h i _).1)]

def raw (d : Rods X R) (w : ℝ) := s.lim (size d w)

theorem size_bounds {d : Rods X R} {w a b} (hb : 0 ≤ b)
    (lo : Low d w a) (hi : (diag d).AtMost (b-w)) :
    Tendsto (size d w) s.U (𝓝 (raw d w)) ∧ a * X.rank ≤ raw d w ∧ raw d w ≤ b * X.rank := by
  classical
  let n (i : s.ι) := Fintype.card (X.basis i) / (s.K i : ℝ) ^ X.grade
  have nonneg (i) : 0 ≤ size d w i :=
    div_nonneg (Finset.sum_nonneg fun _ _ => reach_nonneg ..) (pow_nonneg (kp i).le _)
  have lower (i) : a * n i ≤ size d w i := by
    unfold n size
    rw [← mul_div_assoc, mul_comm a]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (kp i).le _)
    simpa using Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => lo i x)
  have upper (t) (ht : b < t) : ∀ᶠ i in s.U, size d w i ≤ t * n i := by
    filter_upwards [hi (t-w) (by linarith)] with i e
    unfold n size
    rw [← mul_div_assoc, mul_comm t]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (kp i).le _)
    have each (x) : reach w (s.K i) ‖d i x‖ ≤ t :=
      (reach_le (kp i) (norm_nonneg _) (hb.trans ht.le)).mpr (by simpa [diag_apply] using e x x)
    simpa using Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => each x)
  have lim : Tendsto (size d w) s.U (𝓝 (raw d w)) := by
    apply s.tendsto_lim
    obtain ⟨t,ht⟩ := exists_gt b
    obtain ⟨q,hq⟩ := exists_gt (t * X.rank)
    refine ⟨q,?_⟩
    filter_upwards [upper t ht, (X.tendsto_rank.const_mul t).eventually (gt_mem_nhds hq)]
      with i e f
    rw [abs_of_nonneg (nonneg i)]
    exact e.trans (le_of_lt f)
  refine ⟨lim, le_of_tendsto_of_tendsto' (X.tendsto_rank.const_mul a) lim lower, ?_⟩
  apply ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] b) (𝓝 b)).mul_const _)
  exact (show ∀ᶠ t in 𝓝[>] b, b < t from self_mem_nhdsWithin).mono fun t ht =>
    le_of_tendsto_of_tendsto lim (X.tendsto_rank.const_mul t) (upper t ht)

theorem Low.zero (d : Rods X R) (w) : Low d w 0 :=
  fun _ _ => reach_nonneg ..

theorem raw_split {d : Rods X R} {w b} (hb : 0 ≤ b)
    (hi : (diag d).AtMost (b-w)) (S : ∀ i, Set (X.basis i)) :
    raw d w = raw (sub S d) w + raw (sub Sᶜ d) w := by
  have h (T) := (size_bounds hb (Low.zero (sub T d) w) (atMost_sub T d hi)).1
  apply s.lim_eq
  apply ((h S).add (h Sᶜ)).congr
  exact fun i => (size_split S d w i).symm

theorem rank_split (S : ∀ i, Set (X.basis i)) :
    X.rank = (part S).rank + (part Sᶜ).rank := by
  apply s.lim_eq
  apply (((part S).tendsto_rank).add ((part Sᶜ).tendsto_rank)).congr
  intro i
  dsimp only [part]
  rw [← add_div]
  congr 1
  norm_cast
  classical
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (· ∈ S i))

end Rods
end OAI.NumberTheory.Langlands.OC
