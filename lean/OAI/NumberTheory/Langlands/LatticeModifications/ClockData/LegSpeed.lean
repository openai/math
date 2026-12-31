module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Retune a hub to the chosen leg speeds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

set_option autoImplicit false

open Filter
open scoped Topology

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {p : ℕ} {l : List Leg} {w : c.Panel → ℝ}

private lemma scale_speed (hw : c.Native p l w) (hp : 0 < p) (b : ℝ) :
    ∃ q : ℚ, 0 < q ∧ ∀ i, -Real.log (q * w (.inl i)) ∈ Set.Ioo b (b + Real.log p) := by
  cases isEmpty_or_nonempty Leg
  · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
  let x i := -Real.log (w (.inl i))
  obtain ⟨m, -, low⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨M, -, top⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have h : x M - Real.log p < x m := by
    have z := Real.log_lt_log (hw.pos _) (hw.ratio M m)
    rw [Real.log_mul (by exact_mod_cast hp.ne') (hw.pos _).ne'] at z
    unfold x
    linarith
  obtain ⟨q, ql, qh⟩ := exists_rat_btwn (Real.exp_lt_exp.mpr (sub_lt_sub_right h b))
  have pos := (Real.exp_pos _).trans ql
  refine ⟨q, by exact_mod_cast pos, fun i ↦ ?_⟩
  rw [Real.log_mul pos.ne' (hw.pos _).ne']
  have l1 := low i (Finset.mem_univ _)
  have u1 := top i (Finset.mem_univ _)
  have l2 := (Real.lt_log_iff_exp_lt pos).mpr ql
  have u2 := (Real.log_lt_iff_lt_exp pos).mpr qh
  unfold x at *
  constructor <;> linarith

/-- A column with chosen leg speeds up to a common multiplier, with
short absolute leg clocks. Aux clocks freely chosen by the lemma. -/
theorem Native.leg_speed_output (hw : c.Native p l w) (hp : 0 < p) (b : ℝ) :
    ∃ (q : ℚ) (t : c.Color), 0 < q ∧ ((∀ i, ∃ r : ℚ, (r : ℝ) = w i) → c.RatLen t) ∧
      c.Strict l t ∧ c.Spread (Real.log p) t ∧
      (∀ i j, c.time t (.inl i) j ∈ Set.Ioo b (b + Real.log p)) ∧
      (∀ i j, c.time t (.inr i) j ∈ Set.Ioo 0 (1/2)) ∧
      ∀ i, c.speed t (.inl i) = q * w (.inl i) := by
  obtain ⟨q, qp, h⟩ := scale_speed hw hp b
  let x i := -Real.log (q * w (.inl i))
  have pw i := mul_pos (show (0:ℝ) < q by exact_mod_cast qp) (hw.pos i)
  have margins : ∀ᶠ e in 𝓝 (0 : ℝ),
      (∀ i, b + e < x i ∧ x i + e < b + Real.log p) ∧
        l.Pairwise (fun i j ↦ x i + 2*e < x j) := by
    rw [eventually_and, eventually_all]
    constructor
    · intro i
      rw [eventually_and]
      constructor
      · refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
        simpa using (h i).1
      · refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
        simpa using (h i).2
    · simp only [List.pairwise_iff_get, eventually_all]
      intro i j ij
      refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
      simp only [Set.mem_ofPred_eq, mul_zero, add_zero]
      exact neg_lt_neg (Real.log_lt_log (pw _) (mul_lt_mul_of_pos_left
        (List.pairwise_iff_get.mp hw.pairwise i j ij) (by exact_mod_cast qp)))
  obtain ⟨e, ⟨xm, xo⟩, ep⟩ := ((margins.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin)).exists
  obtain ⟨t, tr, ts, tiny⟩ := c.exists_short_strict (List.nodup_nil)
    (lt_min ep (show 0 < (1:ℝ)/2 by norm_num))
  have short j : t j ∈ Set.Ioo 0 e :=
    ⟨(tiny j).1, (lt_min_iff.mp (tiny j).2).1⟩
  let u := c.shift (fun i ↦ x i - t (c.onset (.inl i))) t
  have xl i j : x i < c.time u (.inl i) j + e := by
    simp [u, shift, time, extend]
    linarith [(short ⟨.inl i, j⟩).1, (short (c.onset (.inl i))).2]
  have xu i j : c.time u (.inl i) j < x i + e := by
    simp [u, shift, time, extend]
    linarith [(short ⟨.inl i, j⟩).2, (short (c.onset (.inl i))).1]
  have band i j : c.time u (.inl i) j ∈ Set.Ioo b (b + Real.log p) :=
    ⟨by linarith [(xm i).1, xl i j], (xu i j).trans (xm i).2⟩
  refine ⟨q, u, qp, ?_, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, band, ?_, ?_⟩
  · intro rat
    rintro ⟨i|i, j⟩
    · obtain ⟨s, hs⟩ := tr ⟨.inl i, j⟩
      obtain ⟨a, ha⟩ := tr (c.onset (.inl i))
      obtain ⟨r, hr⟩ := rat (.inl i)
      refine ⟨s * ((q*r)⁻¹ / a), ?_⟩
      push_cast
      rw [hr, ha, hs]
      simp only [len, u, shift, extend, Sum.elim_inl, x, Real.exp_add, Real.exp_sub,
        Real.exp_neg, Real.exp_log (pw _)]
    · simpa [len, u, shift, extend] using tr ⟨.inr i, j⟩
  · intro i j k jk
    exact add_lt_add_left (ts.basic.mono i jk) _
  · intro i j k
    simpa [time, u, shift] using ts.basic.band_lt i j k
  · intro i
    simpa [time, u, shift, extend] using ts.basic.aux i
  · refine xo.imp ?_
    intro i i' h j j'
    linarith [xu i j, xl i' j']
  · intro i j i' j'
    linarith [(band i j).2, (band i' j').1]
  · intro i j
    simp only [time, u, shift, extend, Sum.elim_inr, Pi.zero_apply, add_zero]
    exact ⟨(tiny _).1, (lt_min_iff.mp (tiny _).2).2⟩
  · intro i
    have : u (c.onset (.inl i)) = x i := by
      change t _ + (x i - t _) = _
      ring
    rw [speed, len, this]
    simp [x, Real.exp_neg, Real.exp_log (pw _)]

theorem Native.leg_speed_aux_real (hw : c.Native p l w) (hp : 0 < p) (b : ℝ) :
    ∃ (q : ℚ) (t : c.Color), 0 < q ∧ c.Strict l t ∧ c.Spread (Real.log p) t ∧
      (∀ i j, c.time t (.inl i) j ∈ Set.Ioo b (b + Real.log p)) ∧
      (∀ i j, c.time t (.inr i) j ∈ Set.Ioo 0 (1/2)) ∧
      ∀ i, c.speed t (.inl i) = q * w (.inl i) := by
  obtain ⟨q, t, pos, r, a⟩ := hw.leg_speed_output hp b
  exact ⟨q, t, pos, a⟩

theorem Native.leg_speed_aux (hw : c.Native p l w) (hp : 0 < p)
    (rat : ∀ i, ∃ r : ℚ, (r : ℝ) = w i) (b : ℝ) :
    ∃ (q : ℚ) (t : c.Color), 0 < q ∧ c.RatLen t ∧ c.Strict l t ∧ c.Spread (Real.log p) t ∧
      (∀ i j, c.time t (.inl i) j ∈ Set.Ioo b (b + Real.log p)) ∧
      (∀ i j, c.time t (.inr i) j ∈ Set.Ioo 0 (1/2)) ∧
      ∀ i, c.speed t (.inl i) = q * w (.inl i) := by
  obtain ⟨q, t, pos, r, a⟩ := hw.leg_speed_output hp b
  exact ⟨q, t, pos, r rat, a⟩

theorem Native.leg_speed (hw : c.Native p l w) (hp : 0 < p)
    (rat : ∀ i, ∃ r : ℚ, (r : ℝ) = w i) (b : ℝ) :
    ∃ (q : ℚ) (t : c.Color), 0 < q ∧ c.RatLen t ∧ c.Strict l t ∧ c.Spread (Real.log p) t ∧
      (∀ i j, c.time t (.inl i) j ∈ Set.Ioo b (b + Real.log p)) ∧
      ∀ i, c.speed t (.inl i) = q * w (.inl i) := by
  obtain ⟨q, t, pos, r, s, sp, hi, -, eq⟩ := hw.leg_speed_aux hp rat b
  exact ⟨q, t, pos, r, s, sp, hi, eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
