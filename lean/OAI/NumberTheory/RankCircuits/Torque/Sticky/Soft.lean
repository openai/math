module

public import OAI.NumberTheory.RankCircuits.Torque.Sticky.Rank
public import OAI.NumberTheory.RankCircuits.Window.Heat.Clip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sticky

open Window Filter
open scoped Topology

def soft (t v : ℝ) := v - clip t v

lemma soft_neg (t v : ℝ) : soft t (-v) = -soft t v := by unfold soft; rw [clip_neg]; ring

lemma soft_eq {t v} (ht : |v| ≤ t) : soft t v = 0 := sub_eq_zero.mpr (clip_of_abs_le ht).symm

lemma soft_ge {t v} (ht : 0 ≤ t) (hv : t ≤ v) : soft t v = v - t := by
  unfold soft
  rw [clip_eq_min_max ht, min_eq_left (hv.trans (le_max_right _ _))]

lemma soft_nonneg {t v} (hv : 0 ≤ v) : 0 ≤ soft t v := by
  apply sub_nonneg.mpr
  exact (le_abs_self _).trans <| (clip_le _ _).trans (abs_of_nonneg hv).le

lemma abs_soft' {t} (ht : 0 ≤ t) {v} (hv : 0 ≤ v) :
    |soft t v| = max (|v|-t) 0 := by
  rw [abs_of_nonneg (soft_nonneg hv)]
  rcases le_total |v| t with h|h
  · rw [soft_eq h, max_eq_right (sub_nonpos.mpr h)]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rw [abs_of_nonneg hv] at h ⊢
    exact soft_ge ht h

lemma abs_soft {t} (ht : 0 ≤ t) (v) : |soft t v| = max (|v|-t) 0 := by
  rcases le_total 0 v with h|h
  · exact abs_soft' ht h
  · simpa only [soft_neg, abs_neg] using abs_soft' ht (neg_nonneg.mpr h)


lemma abs_soft_mono {t t' v v'} (ht : 0 ≤ t) (ht' : t ≤ t') (hv : |v'| ≤ |v|) :
    |soft t' v'| ≤ |soft t v| := by
  rw [abs_soft ht, abs_soft (ht.trans ht')]
  exact max_le_max (sub_le_sub hv ht') le_rfl

lemma soft_sub_left (t t' v : ℝ) : |soft t v - soft t' v| ≤ |t-t'| := by
  unfold soft
  rw [← abs_neg, show -(v-clip t v - (v-clip t' v)) = clip t v - clip t' v by ring]
  exact clip_sub_left_le ..

lemma soft_sub (t v w : ℝ) : |soft t v - soft t w| ≤ 2*|v-w| := by
  rw [soft, soft, sub_sub_sub_comm, two_mul]
  exact (abs_sub ..).trans <| add_le_add le_rfl (clip_sub_le ..)

/-- Direction at the clipped velocity; pulse sign breaks ties. -/
def aim (s t v : ℝ) : ℝ := if t < v then 1 else if t < -v then -1 else s

lemma aim_sign {s} (hs : IsSign s) (t v) : IsSign (aim s t v) := by
  unfold aim
  split
  · left; rfl
  split
  · right; rfl
  · exact hs

lemma aim_eq (s) {t v} (hv : |v| ≤ t) : aim s t v = s := by
  rw [aim, ite_eq_right (not_lt.mpr (abs_le.mp hv).2)]
  exact ite_eq_right (not_lt.mpr (neg_le.mpr (abs_le.mp hv).1))


lemma aim_v {t} (ht : 0 ≤ t) {v} (hv : t < |v|) (s) : aim s t v * v = |v| := by
  rcases lt_abs.mp hv with h|h
  · rw [aim, ite_eq_left h, one_mul, abs_of_pos (ht.trans_lt h)]
  · rw [aim, ite_eq_right (by linarith), ite_eq_left h, neg_one_mul, abs_of_neg (by linarith)]

lemma aim_soft {t} (ht : 0 ≤ t) {t'} (ht' : t ≤ t') (s v) :
    aim s t v * soft t' v = |soft t' v| := by
  rcases le_or_gt |v| t with h|h
  · rw [soft_eq (h.trans ht'), mul_zero, abs_zero]
  rcases lt_abs.mp h with u|u
  · rw [aim, ite_eq_left u, one_mul, abs_of_nonneg (soft_nonneg (ht.trans u.le))]
  · have q : 0 ≤ soft t' (-v) := soft_nonneg (ht.trans u.le)
    rw [soft_neg, neg_nonneg] at q
    rw [aim, ite_eq_right (by linarith), ite_eq_left u, neg_one_mul, abs_of_nonpos q]

lemma eventually_walk {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : f 0 < g 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ g t :=
  (Tendsto.eventually_lt (hf.continuousWithinAt) (hg.continuousWithinAt) h).mono fun _ => le_of_lt

lemma aim_slope {t} (ht : 0 ≤ t) (v) {s} (hs : IsSign s) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ aim s t v * (soft t v + s*h) := by
  rcases le_or_gt |v| t with u|u
  · filter_upwards with h
    rw [aim_eq s u, soft_eq u, zero_add, ← mul_assoc, ← pow_two, hs.square, one_mul]
  · apply eventually_walk
    · fun_prop
    · fun_prop
    · rw [mul_zero, add_zero, aim_soft ht le_rfl, abs_soft ht]
      exact lt_max_of_lt_left (sub_pos.mpr u)

lemma aim_tick {t} (ht : 0 ≤ t) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), soft (t+h) v =
      soft t v - h*(aim 1 t v + aim (-1) t v)/2 := by
  rcases le_or_gt |v| t with u|u
  · filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
    rw [aim_eq 1 u, aim_eq (-1) u, soft_eq u, soft_eq (u.trans (by linarith))]
    ring
  rcases lt_abs.mp u with w|w
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr w)] with h ⟨hp, tick⟩
    rw [aim, ite_eq_left w, aim, ite_eq_left w, soft_ge ht w.le,
      soft_ge (by linarith) (by linarith)]
    ring
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr w)] with h ⟨hp, tick⟩
    rw [aim, ite_eq_right (by linarith), ite_eq_left w, aim, ite_eq_right (by linarith), ite_eq_left w]
    have p := soft_ge ht w.le
    have q : soft (t+h) (-v) = -v-(t+h) := soft_ge (by linarith) (by linarith)
    rw [soft_neg] at p q
    linarith

end OAI.NumberTheory.RankCircuits.Sticky
