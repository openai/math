module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Clock

/-!
# Estimates for the period clock

Both heights grow as constants times t^100.
The prefix ratio is exact, since we choose rational relative breadth.
Clock selection lemma for contradiction arguments.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Filter
open scoped Topology

namespace Challenge

variable (c : Challenge)

theorem ε_mul_n (t : ℕ) : c.ε * (c.n t : ℝ) = c.b t := by
  unfold ε b n
  cases c.rank
  · simp only [Bool.cond_false, one_div, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr c.N_pos.ne' : (c.N : ℝ) ≠ 0)]
  · simp

theorem b_div_n {t : ℕ} (ht : 0 < t) : (c.b t : ℝ) / c.n t = c.ε :=
  (div_eq_iff (Nat.cast_ne_zero.mpr (c.n_pos ht).ne')).mpr (c.ε_mul_n t).symm

theorem n_top : Tendsto c.n atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ c.N_pos)
    (tendsto_pow_atTop (by decide : (100 : ℕ) ≠ 0))

theorem n'_top : Tendsto c.n' atTop atTop := by
  apply tendsto_natCast_atTop_iff (R := ℝ) |>.mp
  exact tendsto_atTop_mono (fun t => (c.n'_bounds t).1)
    (Tendsto.const_mul_atTop c.ratio_pos (tendsto_natCast_atTop_atTop.comp c.n_top))

theorem height_top (s : Bool) : Tendsto (fun t => c.height t s) atTop atTop := by
  cases s
  · exact c.n_top
  · exact c.n'_top

theorem tendsto_ratio : Tendsto (fun t => (c.n' t : ℝ) / c.n t) atTop (𝓝 c.ratio) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun t => c.ratio + 1 / c.n t) ?_ ?_ ?_
  · have : Tendsto (fun t => 1 / (c.n t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp c.n_top)
    simpa using this.const_add c.ratio
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (le_div_iff₀ (Nat.cast_pos.mpr <| c.n_pos ht)).mpr (c.n'_bounds t).1
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have : 0 < (c.n t : ℝ) := Nat.cast_pos.mpr (c.n_pos ht)
    rw [div_le_iff₀ this, add_mul, div_mul_cancel₀ _ this.ne']
    exact (c.n'_bounds t).2

theorem n_lim : Tendsto (fun t => (c.n t : ℝ) / t ^ 100) atTop (𝓝 c.N) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [n, (pow_ne_zero 100 (Nat.cast_ne_zero.mpr ht.ne' : (t : ℝ) ≠ 0))]

theorem n'_lim : Tendsto (fun t => (c.n' t : ℝ) / t ^ 100)
    atTop (𝓝 (c.ratio * c.N)) := by
  apply (c.tendsto_ratio.mul c.n_lim).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (c.n_pos ht).ne' : (c.n t : ℝ) ≠ 0)]

theorem height_lim (s : Bool) : ∃ l : ℝ, 0 < l ∧
    Tendsto (fun t => (c.height t s : ℝ) / t ^ 100) atTop (𝓝 l) := by
  cases s
  · exact ⟨_, Nat.cast_pos.mpr c.N_pos, c.n_lim⟩
  · exact ⟨_, mul_pos c.ratio_pos (Nat.cast_pos.mpr c.N_pos), c.n'_lim⟩

theorem height_eventually (s : Bool) :
    ∀ᶠ t in atTop, t ^ 99 ≤ c.height t s ∧ c.height t s ≤ t ^ 101 := by
  obtain ⟨l, hl, h⟩ := c.height_lim s
  have h₁ : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun t : ℕ => 1 / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h₁
  filter_upwards [eventually_gt_atTop 0, h₂.eventually_lt h hl,
      h.eventually (gt_mem_nhds (lt_add_one l)), h₁.eventually (eventually_ge_atTop (l + 1))]
    with t ht ha hb hc
  have : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  constructor
  · suffices (t : ℝ) ^ 99 ≤ c.height t s by exact_mod_cast this
    refine le_of_eq_of_le ?_ ((le_div_iff₀ (by positivity)).mp ha.le)
    rw [show 100 = 99 + 1 from rfl, pow_succ' _ 99, ← mul_assoc,
      div_mul_cancel₀ _ this.ne', one_mul]
  · suffices (c.height t s : ℝ) ≤ (t : ℝ) ^ 101 by exact_mod_cast this
    rw [show 101 = 100 + 1 from rfl, pow_succ']
    exact (div_le_iff₀ (by positivity)).mp (hb.le.trans hc)

end Challenge

theorem Clock.exists_of_frequently {p : ℕ → Prop} (h : ∃ᶠ t in atTop, p t) :
    ∃ s : Clock, ∀ i, p (s.t i) := by
  have : ∀ i, ∃ t, i < t ∧ p t :=
    fun i => (h.and_eventually (eventually_gt_atTop i)).exists.imp fun _ => And.symm
  choose t ht hp using this
  exact ⟨⟨t, fun i => Nat.zero_le i |>.trans_lt (ht i),
    tendsto_atTop_mono (fun i => (ht i).le) tendsto_id⟩, hp⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
