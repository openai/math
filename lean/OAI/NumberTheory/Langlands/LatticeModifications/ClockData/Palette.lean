module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.PaletteDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Properties of worker variants

Chamber-preserving, continuous, shift-equivariant perturbations in the padded layout.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

variable {Leg : Type} (c : ClockData Leg)

section Perturb

variable (t : c.Color) (j : c.Jump) (b : Bool)

lemma slack_nonneg : 0 ≤ c.slack t j :=
  div_nonneg (le_max_left ..) (by norm_num)

lemma slack_lt : c.slack t j < 1 / 2 := by
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact max_lt zero_lt_one <| lt_of_le_of_lt (min_le_left ..)
    (sub_lt_self _ (Real.exp_pos _))

lemma slack_pos_iff : 0 < c.slack t j ↔ c.lower t j < t j ∧ t j < c.upper t j := by
  rw [slack, div_pos_iff_of_pos_right (by norm_num)]
  simp only [lt_sup_iff, lt_self_iff_false, false_or, lt_inf_iff, sub_pos,
    Real.one_lt_exp_iff, Real.exp_lt_one_iff, sub_neg, neg_neg_iff_pos,
    c.knob.property, true_and]

lemma wiggleScale_pos : 0 < c.wiggleScale t j b := by
  have := c.slack_nonneg t j
  have := c.slack_lt t j
  unfold wiggleScale; split <;> linarith

@[simp] lemma wiggle_self :
    c.wiggle t j b j = t j + Real.log (c.wiggleScale t j b) := by simp only [wiggle, ↓reduceIte]

lemma wiggle_of_ne {k} (hk : k ≠ j) : c.wiggle t j b k = t k :=
  ite_eq_right hk

lemma len_wiggle_self : c.len (c.wiggle t j b) j = c.len t j * c.wiggleScale t j b := by
  rw [len, wiggle_self, Real.exp_add, Real.exp_log (c.wiggleScale_pos ..)]
  rfl

lemma len_wiggle_sum (k) :
    c.len (c.wiggle t j false) k + c.len (c.wiggle t j true) k = 2 * c.len t k := by
  by_cases h : k = j
  · subst k
    simp only [len_wiggle_self, wiggleScale, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [len, wiggle_of_ne c t j _ h, two_mul]

private lemma knob_aux {a d : ℝ} (hd : 0 < d) (h : a ≤ d) : max 0 a / 2 < d :=
  (div_lt_iff₀ (by norm_num)).mpr ((max_le hd.le h).trans_lt (by linarith))

lemma wiggle_or :
    c.wiggle t j b = t ∨
      (0 < c.slack t j ∧ c.wiggle t j b j ∈ Set.Ioo (c.lower t j) (c.upper t j)) := by
  rcases (c.slack_nonneg t j).eq_or_lt with h|h
  · left; funext k
    by_cases hk : k = j
    · simp only [hk, wiggle_self, wiggleScale, ← h, add_zero, sub_zero, ite_self, Real.log_one]
    · exact c.wiggle_of_ne _ _ _ hk
  right
  refine ⟨h, ?_⟩
  rw [wiggle_self, Set.mem_Ioo, ← sub_lt_iff_lt_add', ← lt_sub_iff_add_lt',
    ← Real.exp_lt_exp, Real.exp_log (c.wiggleScale_pos ..)]
  nth_rw 2 [← Real.exp_lt_exp]
  rw [Real.exp_log (c.wiggleScale_pos ..)]
  obtain ⟨hl, hu⟩ := (c.slack_pos_iff ..).mp h
  have h₁ : c.slack t j < 1 - Real.exp (c.lower t j - t j) :=
    knob_aux
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hl)))
      ((min_le_right ..).trans (min_le_left ..))
  have h₂ : c.slack t j < Real.exp (c.upper t j - t j) - 1 :=
    knob_aux
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr hu)))
      ((min_le_right ..).trans (min_le_right ..))
  unfold wiggleScale; split <;> constructor <;> linarith

end Perturb

section Knob

variable (t : c.Color)

lemma wiggle_lt_knob (j b k) :
    |c.wiggle t j b k - t k| < c.knob.val := by
  have hp := c.knob.property
  by_cases hk : k = j
  · subst k
    rw [wiggle_self, add_sub_cancel_left, abs_lt]
    rw [← Real.exp_lt_exp, Real.exp_log (c.wiggleScale_pos ..)]
    nth_rw 2 [← Real.exp_lt_exp]
    rw [Real.exp_log (c.wiggleScale_pos ..)]
    have h : c.slack t j < 1 - Real.exp (-c.knob.val) :=
      knob_aux (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp))) (min_le_left ..)
    have := c.slack_nonneg t j
    have := Real.add_one_le_exp c.knob.val
    have := Real.add_one_le_exp (-c.knob.val)
    unfold wiggleScale; split <;> constructor <;> linarith
  · rwa [c.wiggle_of_ne _ _ _ hk, sub_self, abs_zero]

lemma variantColor_lt_knob (v j) :
    |c.variantColor t v j - t j| < c.knob.val := by
  rcases v with _ | (⟨j', b⟩|_)
  · simpa only [variantColor, sub_self, abs_zero] using c.knob.property
  · exact c.wiggle_lt_knob t j' b j
  · simpa only [variantColor, sub_self, abs_zero] using c.knob.property

lemma extraGap_le_knob (j) : c.extraGap t j ≤ c.knob.val :=
  min_le_left ..

lemma extraGap_lower (j) : c.extraGap t j ≤ t j - c.lower t j :=
  (min_le_right ..).trans (min_le_left ..)

lemma extraGap_upper (j) : c.extraGap t j ≤ c.upper t j - t j :=
  (min_le_right ..).trans (min_le_right ..)

lemma extraTime_lt_knob (i b) : c.extraTime t i b - t (c.onset i) < c.knob.val := by
  simp only [extraTime, add_sub_cancel_left]
  split <;> linarith [c.extraGap_le_knob t (c.onset i), c.knob.property]

lemma extraTime_diff_lt_knob (i) : c.extraTime t i true - c.extraTime t i false < c.knob.val := by
  simp only [extraTime, Bool.false_eq_true, ↓reduceIte]
  linarith [c.extraGap_le_knob t (c.onset i), c.knob.property]

end Knob

section Shift

variable (t : c.Color) (r : Leg → ℝ)

lemma lower_shift (j) : c.lower (c.shift r t) j = c.lower t j + c.extend r j.1 := by
  unfold lower
  split
  · rfl
  · rcases j with ⟨i, j⟩
    cases i with
    | inl _ => rfl
    | inr _ => exact add_sub_right_comm _ _ _

lemma upper_shift (j) : c.upper (c.shift r t) j = c.upper t j + c.extend r j.1 := by
  unfold upper
  split
  · rfl
  · rcases j with ⟨i, j⟩
    cases i with
    | inl _ => rfl
    | inr _ => exact add_right_comm _ _ _

lemma slack_shift (j) : c.slack (c.shift r t) j = c.slack t j := by
  simp only [slack, lower_shift, shift_apply, upper_shift, add_sub_add_right_eq_sub]

lemma wiggle_shift (j b) : c.wiggle (c.shift r t) j b = c.shift r (c.wiggle t j b) := by
  funext k
  rw [shift_apply]
  by_cases h : k = j
  · subst k
    simp only [wiggle_self, wiggleScale, slack_shift, shift_apply]
    rw [add_right_comm]
  · rw [c.wiggle_of_ne _ _ _ h, c.wiggle_of_ne _ _ _ h]
    rfl

lemma variantColor_shift (v) :
    c.variantColor (c.shift r t) v = c.shift r (c.variantColor t v) := by
  rcases v with _ | (⟨j, b⟩|_)
  · rfl
  · exact c.wiggle_shift ..
  · rfl

lemma variantColor_fold (p f v) :
    c.variantColor (c.fold p f t) v = c.fold p f (c.variantColor t v) :=
  c.variantColor_shift ..

lemma extraTime_shift (i b) :
    c.extraTime (c.shift r t) i b = c.extraTime t i b + c.extend r i := by
  simp only [extraTime, extraGap, shift_apply, lower_shift, upper_shift, add_sub_add_right_eq_sub]
  exact add_right_comm ..

lemma variantScalar_shift (v) :
    c.variantScalar (c.shift r t) v = (c.variantScalar t v).map
      (fun s ↦ (s.1, s.2 + c.extend r s.1)) := by
  rcases v with _ | (_ | ⟨i, b⟩)
  · rfl
  · rfl
  · simp only [variantScalar, Option.map_some, extraTime_shift]

end Shift

section Topology

lemma continuous_lower (j) : Continuous fun t ↦ c.lower t j := by
  unfold lower
  by_cases h : 0 < j.2.val
  · simp only [ite_eq_left h]
    exact continuous_apply _
  · simp only [ite_eq_right h]
    rcases j with ⟨_ | _, _⟩
    · exact continuous_apply _
    · exact (continuous_apply _).sub continuous_const

lemma continuous_upper (j) : Continuous fun t ↦ c.upper t j := by
  unfold upper
  by_cases h : j.2.val + 1 < c.num j.1
  · simp only [dite_eq_left h]
    exact continuous_apply _
  · simp only [dite_eq_right h]
    rcases j with ⟨_ | _, _⟩
    · exact continuous_apply _
    · exact (continuous_apply _).add continuous_const

lemma continuous_slack (j) : Continuous fun t ↦ c.slack t j :=
  (continuous_const.max <| continuous_const.min <|
    (continuous_const.sub <| ((c.continuous_lower j).sub (continuous_apply j)).rexp).min
    (((c.continuous_upper j).sub (continuous_apply j)).rexp.sub continuous_const)).div_const _

lemma continuous_wiggleScale (j b) : Continuous fun t ↦ c.wiggleScale t j b := by
  cases b
  · exact continuous_const.sub (c.continuous_slack _)
  · exact continuous_const.add (c.continuous_slack _)

lemma continuous_wiggle (j b) : Continuous fun t ↦ c.wiggle t j b := by
  refine continuous_pi fun k ↦ ?_
  by_cases h : k = j
  · subst k
    simp only [wiggle_self]
    exact (continuous_apply _).add ((c.continuous_wiggleScale ..).log
      fun _ ↦ (c.wiggleScale_pos ..).ne')
  · simp only [c.wiggle_of_ne _ _ _ h]
    exact continuous_apply _

lemma continuous_variantColor (v) : Continuous fun t ↦ c.variantColor t v := by
  rcases v with _ | (⟨j, b⟩|_)
  · exact continuous_id
  · exact c.continuous_wiggle ..
  · exact continuous_id

lemma continuous_extraGap (j) : Continuous fun t ↦ c.extraGap t j :=
  continuous_const.min <| ((continuous_apply _).sub (c.continuous_lower _)).min
    ((c.continuous_upper _).sub (continuous_apply _))

lemma continuous_extraTime (i b) : Continuous fun t ↦ c.extraTime t i b :=
  (continuous_apply _).add ((c.continuous_extraGap _).mul continuous_const)

end Topology

variable {c} {t : c.Color}

lemma Basic.lower_lt (h : c.Basic t) {i : c.Panel} {j} (hj : 0 < j.val) :
    c.lower t ⟨i, j⟩ < c.time t i j := by
  simp only [lower, ite_eq_left hj]
  exact h.mono i (Fin.mk_lt_mk.mpr (by omega))

lemma Basic.lt_upper (h : c.Basic t) {i : c.Panel} {j} (hj : j.val + 1 < c.num i) :
    c.time t i j < c.upper t ⟨i, j⟩ := by
  simp only [upper, dite_eq_left hj]
  exact h.mono i (Fin.mk_lt_mk.mpr (by omega))

lemma Basic.slack_pos (h : c.Basic t) {i : c.Panel} {j}
    (hlo : 0 < j.val) (hhi : j.val + 1 < c.num i) : 0 < c.slack t ⟨i, j⟩ :=
  (c.slack_pos_iff ..).2 ⟨h.lower_lt hlo, h.lt_upper hhi⟩

lemma Basic.aux_slack_pos (h : c.Basic t) (i j) : 0 < c.slack t ⟨.inr i, j⟩ := by
  apply (c.slack_pos_iff ..).2
  rcases (show ∀ n : Fin 2, n = 0 ∨ n = 1 by decide) j with rfl | rfl
  · exact ⟨sub_lt_comm.mpr (h.aux i),
      h.lt_upper (i := .inr i) (j := (0 : Fin 2)) (show 0 + 1 < 2 by decide)⟩
  · exact ⟨h.lower_lt (i := .inr i) (j := (1 : Fin 2)) (show 0 < 1 by decide),
      sub_lt_iff_lt_add'.mp (h.aux i)⟩

lemma extraTime_chain {i} (hi : 0 < c.slack t (c.onset i)) :
    t (c.onset i) < c.extraTime t i false ∧
      c.extraTime t i false < c.extraTime t i true ∧
      c.extraTime t i true < c.upper t (c.onset i) ∧
      c.extraTime t i true - t (c.onset i) < t (c.onset i) - c.lower t (c.onset i) := by
  obtain ⟨hl, hu⟩ := (c.slack_pos_iff ..).1 hi
  have h₁ : 0 < c.extraGap t (c.onset i) :=
    lt_min c.knob.property (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
  have := c.extraGap_lower t (c.onset i)
  have := c.extraGap_upper t (c.onset i)
  simp only [extraTime, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma variantColor_changed {v j} (hn : c.variantColor t v j ≠ t j) :
    c.variantColor t v j ∈ Set.Ioo (c.lower t j) (c.upper t j) ∧
      ∀ k, k ≠ j → c.variantColor t v k = t k := by
  rcases v with _ | (⟨j', b⟩|_)
  · exact (hn rfl).elim
  · simp only [variantColor] at hn ⊢
    obtain rfl : j = j' := by
      by_contra h
      exact hn (c.wiggle_of_ne _ _ _ h)
    rcases c.wiggle_or t j b with he | ⟨_, hh⟩
    · exact (hn (congrFun he j)).elim
    · exact ⟨hh, fun _ ↦ c.wiggle_of_ne _ _ _⟩
  · exact (hn rfl).elim

lemma leg_variant_sandwich (c : ClockData Leg) (t) (v) (i j) :
    ∃ k k', c.time (c.variantColor t v) (.inl i) j ∈
      Set.Icc (c.time t (.inl i) k) (c.time t (.inl i) k') := by
  simp only [time]
  by_cases he : c.variantColor t v ⟨.inl i, j⟩ = t ⟨.inl i, j⟩
  · rw [he]; exact ⟨j, j, le_rfl, le_rfl⟩
  obtain ⟨⟨hl, hu⟩, _⟩ := variantColor_changed he
  obtain ⟨k, hk⟩ : ∃ k, c.lower t ⟨.inl i, j⟩ = t ⟨.inl i, k⟩ := by
    unfold lower; split <;> exact ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k, c.upper t ⟨.inl i, j⟩ = t ⟨.inl i, k⟩ := by
    unfold upper; split <;> exact ⟨_, rfl⟩
  rw [hk] at hl; rw [hk'] at hu
  exact ⟨k, k', hl.le, hu.le⟩

lemma Basic.variantColor (h : c.Basic t) (v) : c.Basic (c.variantColor t v) where
  mono i j k hjk := by
    unfold time
    by_cases he : c.variantColor t v ⟨i, j⟩ = t ⟨i, j⟩
    · rw [he]
      by_cases he' : c.variantColor t v ⟨i, k⟩ = t ⟨i, k⟩
      · rw [he']; exact h.mono _ hjk
      apply lt_of_le_of_lt _ (variantColor_changed he').1.1
      simp only [lower, ite_eq_left (show 0 < k.val by omega)]
      exact (h.mono _).monotone (by change j.val ≤ k.val - 1; omega)
    obtain ⟨⟨_, hu⟩, hk⟩ := variantColor_changed he
    have hne : (⟨i, k⟩ : c.Jump) ≠ ⟨i, j⟩ := by
      simpa using hjk.ne'
    rw [hk _ hne]
    apply hu.trans_le
    simp only [upper, dite_eq_left (show j.val + 1 < c.num i by omega)]
    exact (h.mono _).monotone (by change j.val + 1 ≤ k.val; omega)
  band_lt i j k := by
    obtain ⟨_, _, _, hu⟩ := c.leg_variant_sandwich t v i j
    obtain ⟨_, _, hl, _⟩ := c.leg_variant_sandwich t v i k
    exact lt_of_le_of_lt (sub_le_sub hu hl) (h.band_lt ..)
  aux i := by
    let j : c.Jump := ⟨.inr i, (0 : Fin 2)⟩
    let k : c.Jump := ⟨.inr i, (1 : Fin 2)⟩
    let t' := c.variantColor t v
    change t' k - t' j < _
    by_cases hj : t' j = t j
    · rw [hj]
      by_cases hk : t' k = t k
      · rw [hk]
        exact h.aux i
      · exact sub_lt_iff_lt_add'.mpr (variantColor_changed hk).1.2
    · have hk : t' k = t k := (variantColor_changed hj).2 k (by simp [k, j])
      rw [hk]
      exact sub_lt_comm.mpr (variantColor_changed hj).1.1

lemma Before.variantColor {i i'} (h : c.Before t i i') (v) :
    c.Before (c.variantColor t v) i i' := by
  intro j k
  obtain ⟨_, _, _, hu⟩ := c.leg_variant_sandwich t v i j
  obtain ⟨_, _, hl, _⟩ := c.leg_variant_sandwich t v i' k
  exact lt_of_le_of_lt hu ((h ..).trans_le hl)

lemma Strict.variantColor {l} (h : c.Strict l t) (v) : c.Strict l (c.variantColor t v) :=
  ⟨h.basic.variantColor _, h.pairwise.imp (fun h' ↦ h'.variantColor _)⟩

lemma Spread.variantColor {b} (h : c.Spread b t) (v) : c.Spread b (c.variantColor t v) := by
  intro i j i' j'
  obtain ⟨_, _, _, hu⟩ := c.leg_variant_sandwich t v i j
  obtain ⟨_, _, hl, _⟩ := c.leg_variant_sandwich t v i' j'
  exact lt_of_le_of_lt (sub_le_sub hu hl) (h ..)

lemma Chamber.variantColor {p f} (h : c.Chamber p f t) (v) :
    c.Chamber p f (c.variantColor t v) where
  strict := by rw [← variantColor_fold]; exact h.strict.variantColor _
  spread := by rw [← variantColor_fold]; exact h.spread.variantColor _

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
