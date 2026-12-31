module

public import OAI.NumberTheory.Langlands.Search.Tile.Ratio.Shrink
public import OAI.NumberTheory.Langlands.Search.Tile.PathTarget
import OAI.NumberTheory.Langlands.Search.ScaleSmall

/-!
# Zoom size asymptotics
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

open Filter Topology
namespace Large

lemma small (m : ℕ) :
    Tendsto (fun n => (B n : ℝ)^m / N n) atTop (𝓝 0) := by
  simpa using B_small m zero_lt_one

lemma dvd_N (m : ℕ) : ∀ᶠ n in atTop, B n ^ m ∣ N n := by
  filter_upwards [(small m).eventually (gt_mem_nhds zero_lt_one)] with n h
  have e : B n ^ m ≤ N n := by
    exact_mod_cast ((div_lt_one (N_pos' _)).mp h).le
  rw [N_eq,B_eq,← pow_mul] at e ⊢
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp e)

lemma ratio (g : ℕ) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ n in atTop, Ratio g n (B n ^ m) := by
  filter_upwards [dvd_N (m+1)] with n h
  have dvd : N n ∣ M g n := by
    rw [M_eq,T_eq,← pow_mul]
    exact dvd_pow_self _ (by positivity)
  have mesh := h.trans dvd
  rw [pow_succ, ← chunk_mul] at mesh
  exact ⟨Nat.le_self_pow hm.ne' _, (mul_dvd_mul_iff_right (B_pos n).ne').mp mesh⟩

variable {g : ℕ} (a : Ax g) {c : ℝ}

lemma shrink {j j' : ℕ} (lt : j < j') :
    ∀ᶠ n in atTop, ∀ d : Menu n,
      ((zoomAt n a c j).shape (d.stamp a)).Local (zoomAt n a c j') := by
  let m := 10*(j'-j)
  have hm : 0 < m := by unfold m; omega
  filter_upwards [ratio g hm] with n h
  have e : scale n j' = scale n j * B n ^ m := by
    rw [scale,scale,← pow_add,show 10*(j'+1) = 10*(j+1)+m by unfold m;omega]
  apply h.shrink <;> unfold zoomAt <;> split <;>
    simp only [e,Nat.cast_mul] <;> ring

lemma scale_one (n j) : 1 ≤ (scale n j : ℝ) := by
  exact_mod_cast pow_pos (B_pos n) (10*(j+1))

lemma scale_N (j) : ∀ᶠ n in atTop, (scale n j : ℝ) ≤ N n := by
  filter_upwards [dvd_N (10*(j+1))] with n h
  exact Nat.cast_le.mpr (Nat.le_of_dvd (N_pos n) h)

lemma N_one (n) : 1 ≤ (N n : ℝ) := by exact_mod_cast N_pos n

lemma ok (hc : 0 < c) (j) : ∀ᶠ n in atTop, (zoomAt n a c j).OK c := by
  filter_upwards [scale_N j] with n h
  have := N_pos' n
  have : 0 < (scale n j : ℝ) := zero_lt_one.trans_le (scale_one ..)
  unfold zoomAt
  split
  case isTrue ha =>
    refine ⟨by dsimp; positivity, by dsimp; positivity, fun _ => ?_, fun nh => (nh ha).elim⟩
    simp only [Geo.xMax,Geo.yMax]
    constructor <;> field_simp <;> exact h
  case isFalse ha =>
    exact ⟨zero_lt_one, by dsimp; positivity, fun nh => (ha nh).elim,
      fun _ => ⟨rfl,div_le_one_of_le₀
        (h.trans (le_self_pow₀ (N_one n) (by decide))) (by positivity)⟩⟩

lemma cheap (j) :
    Tendsto (fun n => strata n * (zoomAt n a c j).depth) atTop (𝓝 0) := by
  by_cases ha : a = 0
  · have h := (B_small (10*(j+1)) (by norm_num : (0 : ℝ) < 3)).const_mul c
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [strata,zoomAt,ite_eq_left ha,scale,Nat.cast_pow,Real.rpow_ofNat]
    have := N_pos' n
    field_simp
  · refine (small (10*(j+1))).congr fun n => ?_
    simp only [strata,zoomAt,ite_eq_right ha,scale,Nat.cast_pow]
    have := N_pos' n
    field_simp

lemma broad (n j) : (N n : ℝ) ≤ strata n * (zoomAt n a c j).band := by
  have := N_pos' n
  rw [zoomAt,strata]
  split
  · dsimp
    field_simp
    exact scale_one ..
  · simpa using le_self_pow₀ (N_one n) (by decide : (3:ℕ) ≠ 0)

lemma depth_ge (hc : 0 < c) (j) :
    ∀ᶠ n in atTop, 1 ≤ (N n : ℝ)^7 * (zoomAt n a c j).depth := by
  filter_upwards [N_atTop'.eventually (eventually_ge_atTop (1/c))] with n hn
  have := N_pos' n
  rw [div_le_iff₀ hc] at hn
  rw [zoomAt]
  split
  · dsimp
    field_simp
    linear_combination (mul_le_mul_of_nonneg_left (scale_one n j) (zero_le_one.trans hn)) + hn
  · dsimp
    field_simp
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (N_one n)) (scale_one n j)

lemma ample (hc : 0 < c) (k j) : ∀ᶠ n in atTop, (zoomAt n a c j).Ample c k := by
  have h := (cheap a (c := c) j).const_mul 12
  rw [mul_zero] at h
  filter_upwards [ok a hc j, depth_ge a hc j,
    N_atTop'.eventually (eventually_ge_atTop (20 / reserve k)),
    h.eventually (gt_mem_nhds (reserve_pos k))] with n ho hd hn hs
  refine ⟨ho,by rw [mul_assoc]; exact le_of_lt hs, ?_, ?_⟩
  · rw [mul_comm, ← div_le_iff₀ (reserve_pos k)]
    exact hn.trans (broad ..)
  · rw [mul_div_left_comm]
    apply hd.trans
    have q : (N n : ℝ)^7 ≤ T g n / (B n : ℝ) := by
      rw [le_div_iff₀ (B_pos' n)]
      exact_mod_cast Nat.le_of_dvd (T_pos g n)
        (show N n ^ 7 * B n ∣ T g n from
          (mul_dvd_mul_left _ (B_dvd_N n)).trans (N_pow_dvd_T g n (k := 8) (by decide)))
    simpa [mul_comm] using mul_le_mul_of_nonneg_right q ho.depth_pos.le

lemma staff (hc : 0 < c) {k : ℕ} (js : Fin (k+1) → ℕ) (j) (lt : ∀ i, js i < j) :
    ∀ᶠ n in atTop, ∀ R : Orders g n k,
      (∀ i, (R i).Listed (zoomAt n a c (js i))) →
      ∃ K : Kit g n k a, K.zoom = zoomAt n a c j ∧ K.OK c ∧ K.Flush ∧ R.Runs K := by
  filter_upwards [ample a hc k j,
    eventually_all.mpr (fun i => ample a hc k (js i)),
    eventually_all.mpr (fun i => shrink a (c := c) (lt i))]
    with n hz hzi hs R hR
  refine R.staff hz ?_
  intro i q
  obtain ⟨d,e⟩ := hR i q
  rw [← e]
  exact ⟨(hzi i).staffed d, hs i d⟩

end Large
end OAI.NumberTheory.Langlands.Search.Tile
