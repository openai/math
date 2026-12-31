module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Zoom

/-!
# A sublinear zoom choice

Use collar value q'(n) * T_n at depth T_n at aperture j. Suppose
q'(n) → j but room (j−q'(n))*T_n tends to infinity. One can then
use a Zoom whose offset c still points to that value.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology

theorem exists_zoom {j : ℝ} (h : 0 < j) {T q : ℕ → ℝ}
    (ht : Tendsto T atTop atTop) (hq : Tendsto q atTop (𝓝 j))
    (hr : Tendsto (fun n => (j-q n)*T n) atTop atTop) (c : ℝ) :
    ∃ p : ℕ → Grid, Zoom j p ∧ ∀ᶠ n in atTop,
      (p n).T = T n ∧ (p n).aperture c = q n := by
  let r := fun n => q n - c/T n
  have hrq : Tendsto r atTop (𝓝 j) := by
    simpa using hq.sub (tendsto_const_nhds (x:=c) |>.div_atTop ht)
  let good := fun n (g : Grid) =>
    g.j = j ∧ g.q = r n ∧ g.T = T n ∧ g.d*T n ≤ 1/T n
  have far := ht.eventually (eventually_gt_atTop (0:ℝ))
  have gap x : ∀ᶠ n in atTop, r n + x / T n < j := by
    filter_upwards [far,hr.eventually (eventually_gt_atTop (x-c))] with n hn he
    have he := (div_lt_iff₀ hn).mpr he
    rw [sub_div] at he
    unfold r; linarith only [he]
  let p := fun n => Classical.epsilon (good n)
  have ok : ∀ᶠ n in atTop, good n (p n) := by
    filter_upwards [far,hrq.eventually (lt_mem_nhds h),gap 0] with n hn hr hg
    exact Classical.epsilon_spec (p:=good n)
      (Grid.exists_fit hn hr (by simpa using hg))
  have aim x : ∀ᶠ n in atTop, (p n).aperture x ≤ (p n).j := by
    filter_upwards [ok, gap x] with n w h
    rw [Grid.aperture,w.1,w.2.1,w.2.2.1]
    exact h.le
  have mesh : Tendsto (fun n => (p n).d*(p n).T) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht)
      (Eventually.of_forall fun n => mul_nonneg (p n).d_pos.le (p n).t_pos.le) ?_
    filter_upwards [ok] with n w
    rw [w.2.2.1]
    exact w.2.2.2
  refine ⟨p,⟨ok.mono fun _ w => w.1,aim, ht.congr' (ok.mono fun _ w => w.2.2.1.symm),
    hrq.congr' (ok.mono fun _ w => w.2.1.symm),mesh⟩,?_⟩
  filter_upwards [ok] with n w
  exact ⟨w.2.2.1,by rw [Grid.aperture,w.2.1,w.2.2.1]; apply sub_add_cancel⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pane
