module

public import OAI.NumberTheory.Langlands.Price.Compare
public import OAI.NumberTheory.Langlands.MassBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantitative band comparisons
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits Filter Topology
open scoped Real

variable {C E : TriCat.{0}} (P : Price C) {A B X : C} {d p : ℝ}

/-! ## Secant bounds -/

lemma abs_turnRe_le_mass (p : ℝ) (X : C) : |turnRe p (P.Z X)| ≤ P.mass X :=
  (abs_turnRe_le ..).trans (P.norm_Z_le_mass _)

lemma abs_turnIm_le_mass (p : ℝ) (X : C) : |turnIm p (P.Z X)| ≤ P.mass X :=
  (abs_turnIm_le ..).trans (P.norm_Z_le_mass _)

lemma turnRe_le_mass (p : ℝ) (X : C) : turnRe p (P.Z X) ≤ P.mass X :=
  (le_abs_self _).trans (P.abs_turnRe_le_mass ..)

lemma cos_mass_le (hd : 0 ≤ d) (w : d < 1/2)
    (i : P.Icc (p-d) (p+d) X) :
    Real.cos (π*d) * P.mass X ≤ turnRe p (P.Z X) := by
  refine le_of_tendsto
    (show ContinuousWithinAt (fun t => Real.cos (π*t) * P.mass X) (Set.Ioi d) d from
      (by fun_prop : Continuous (fun t => Real.cos (π*t) * P.mass X)).continuousWithinAt) ?_
  filter_upwards [Ioo_mem_nhdsGT w] with t ht
  exact P.cos_mul_mass_le_narrow (hd.trans_lt ht.1) ht.2
    ⟨i.1 (sub_lt_sub_left ht.1 _), P.low_mono i.2 (by linarith [ht.1])⟩

lemma pure_Z (i : P.Icc p p X) : P.Z X = P.mass X * ray p := by
  have l := (P.cos_mass_le (d := 0) (p := p) le_rfl (by norm_num)
    (by simpa using i))
  rw [(P.pure_onRay i).turnRe_self] at l
  rw [le_antisymm (by simpa using l) (P.norm_Z_le_mass X)]
  exact P.pure_onRay i

lemma sin_mass_le (hd : 0 < d) (w : d ≤ 1/2)
    (i : P.Icc (p+d) (p+1-d) X) :
    Real.sin (π*d) * P.mass X ≤ turnIm p (P.Z X) := by
  rw [← turnRe_add_half, ← Real.cos_pi_div_two_sub,
    show π/2 - π*d = π * (1/2-d) by ring]
  apply P.cos_mass_le (by linarith) (by linarith)
  rw [show p + 1/2 - (1/2-d) = p+d by ring,
    show p + 1/2 + (1/2-d) = p+1-d by ring]
  exact i

/-- Only cancellation in the overlap band is charged. -/
lemma mass_overlap (hd : 0 ≤ d) (w : d < 1/2) (t : C.ext A X B)
    (a : P.High (p-d) A) (b : P.Low (p+d) B) :
    Real.cos (π*d) * (P.mass A + P.mass B) ≤ P.mass X := by
  -- Trim A above the overlap, B below.
  have s := P.cut (p+d) A
  have u := P.cut (p-d) B
  obtain ⟨V, av, tv⟩ := s.ext.assoc t
  -- tv : lower A → V → B
  obtain ⟨W, bw, t⟩ := tv.assoc' u.ext
  rw [P.mass_split s, P.mass_split u,
    P.mass_split (show P.IsCut (p+d) _ X V from ⟨s.high, P.low_ext tv s.low b, av⟩),
    P.mass_split (show P.IsCut (p-d) W V _ from
      ⟨P.high_ext t (s.high_B a) u.high, u.low, bw⟩)]
  have am := P.cos_mass_le hd w ⟨P.high_ge (s.high_B a), s.low⟩
  have bm := P.cos_mass_le hd w ⟨P.high_ge u.high, u.low_A b⟩
  have wm := P.turnRe_le_mass p W
  rw [P.add t, turnRe_add] at wm
  have le (Y : C) : Real.cos (π*d) * P.mass Y ≤ P.mass Y :=
    mul_le_of_le_one_left (P.mass_nonneg _) (Real.cos_le_one _)
  linarith [le (P.upper (p+d) A), le (P.lower (p-d) B)]

/-! ## Self-improving displacement estimate -/

variable {P} {Q : Price C} {W : C → ℂ} {ε b : ℝ}

lemma Error.mono (h : P.Error W ε) (le : ε ≤ b) : P.Error W b :=
  fun Y => (h Y).trans (mul_le_mul_of_nonneg_right le (P.mass_nonneg Y))

lemma Error.abs_turnIm (h : P.Error W ε) (p : ℝ) (X : C) :
    |turnIm p (W X) - turnIm p (P.Z X)| ≤ ε * P.mass X := by
  rw [← turnIm_sub]
  exact (abs_turnIm_le ..).trans (h X)

lemma Error.abs_turnRe (h : P.Error W ε) (p : ℝ) (X : C) :
    |turnRe p (W X) - turnRe p (P.Z X)| ≤ ε * P.mass X := by
  rw [← turnRe_sub]
  exact (abs_turnRe_le ..).trans (h X)

lemma Error.turnIm_pos (h : P.Error W ε) (hb : 0 < b) (w : b ≤ 1/2)
    (lt : ε < Real.sin (π*b)) (i : P.Icc (p+b) (p+1-b) X) (nz : ¬ IsZero X) :
    0 < turnIm p (W X) := by
  have m := mul_lt_mul_of_pos_right lt (P.mass_pos_iff.mpr nz)
  linarith [(abs_le.mp (h.abs_turnIm p X)).1, P.sin_mass_le hb w i]

lemma Disp.improve_strict (h : P.Disp Q d) (err : P.Error Q.Z ε)
    (hb : 0 < b) (w : b ≤ 1/2) (lt : ε < Real.sin (π*b)) (room : d + b ≤ 1) :
    P.Disp Q b := by
  constructor
  · intro p X
    refine h.compare_high (by linarith) ?_
    intro Y u v
    by_contra nz
    exact (Q.turnIm_nonpos ⟨Q.high_mono (h.high u) (by linarith), v⟩).not_gt
      (err.turnIm_pos hb w lt
        ⟨P.high_ge (by simpa), P.low_mono (h.symm.low v) (by linarith)⟩ nz)
  · intro p
    refine fun {X} => high_imp_iff_low_imp.mp (fun _ =>
      h.symm.compare_high (by linarith) ?_) X
    intro Y u v
    by_contra nz
    have i : P.Icc (p+b-1+b) (p+b-1+1-b) Y :=
      ⟨P.high_ge (P.high_mono (h.symm.high u) (by linarith)), by simpa⟩
    have s := Q.turnIm_nonneg ⟨u, Q.low_mono (h.low v) (by linarith)⟩
    rw [← sub_add_cancel (p+b) 1, turnIm_add_one, neg_nonneg] at s
    exact s.not_gt (err.turnIm_pos hb w lt i nz)

lemma Disp.improve_sin (h : P.Disp Q d) (err : P.Error Q.Z ε)
    (hb : 0 ≤ b) (w : b < 1/2) (lt : ε ≤ Real.sin (π*b)) (room : d + b < 1) :
    P.Disp Q b := by
  apply disp_of_forall
  intro e he
  obtain ⟨c, bc, c'⟩ := exists_between (lt_min (lt_min w he) (show b < 1-d by linarith))
  obtain ⟨⟨cw, ce⟩, cd⟩ : (c < 1/2 ∧ c < e) ∧ c < 1-d := by simpa using c'
  refine (h.improve_strict err (hb.trans_lt bc) cw.le (lt.trans_lt ?_) (by linarith)).mono ce.le
  have aux {x : ℝ} (hx : 0 ≤ x) (xw : x < 1/2) : π*x ∈ Set.Icc (-(π/2)) (π/2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (by positivity), by
      rw [← mul_one_div π 2]
      exact mul_le_mul_of_nonneg_left xw.le Real.pi_pos.le⟩
  exact Real.strictMonoOn_sin (aux hb w) (aux (hb.trans bc.le) cw)
    (mul_lt_mul_of_pos_left bc Real.pi_pos)

lemma arc_nonneg (hε : 0 ≤ ε) : 0 ≤ Real.arcsin ε / π :=
  div_nonneg (Real.arcsin_nonneg.mpr hε) Real.pi_pos.le

lemma arc_lt (hε : ε < 1) : Real.arcsin ε / π < 1/2 := by
  rwa [div_lt_iff₀ Real.pi_pos, one_div_mul_eq_div, Real.arcsin_lt_pi_div_two]

lemma arc_le (hε : 0 ≤ ε) (he : ε ≤ 1) : Real.arcsin ε / π ≤ ε/2 := by
  have i : 2 / π * Real.arcsin ε ≤ ε := by
    simpa [Real.sin_arcsin (show -1 ≤ ε by linarith) he] using
      Real.mul_le_sin (Real.arcsin_nonneg.mpr hε) (Real.arcsin_le_pi_div_two _)
  rw [div_mul_eq_mul_div, mul_div_assoc] at i
  linarith

lemma Disp.improve_arc (h : P.Disp Q d) (err : P.Error Q.Z ε)
    (hε : 0 ≤ ε) (he : ε < 1) (room : d + Real.arcsin ε / π < 1) :
    P.Disp Q (Real.arcsin ε / π) :=
  h.improve_sin err (arc_nonneg hε) (arc_lt he)
    (by rw [mul_div_cancel₀ _ Real.pi_pos.ne', Real.sin_arcsin (by linarith) he.le]) room

/-- vertices:compare. -/
lemma Disp.improve (h : P.Disp Q d) (err : P.Error Q.Z ε)
    (hε : 0 ≤ ε) (room : ε < 1-d) : P.Disp Q ε := by
  rcases le_total d ε with le | le
  · exact h.mono le
  · have he : ε < 1 := by linarith
    have r := arc_le hε he.le
    exact (h.improve_arc err hε he (by linarith)).mono (by linarith)

/-! ## Working with the metric -/

lemma Close.mono (h : P.Close Q d) (le : d ≤ b) : P.Close Q b where
  nonneg := h.nonneg.trans le
  disp := h.disp.mono le
  mass X := (h.mass X).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr le) (P.mass_nonneg _))
  error := h.error.mono (by gcongr)
  mass' X := (h.mass' X).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr le) (Q.mass_nonneg _))
  error' := h.error'.mono (by gcongr)

lemma close_of_forall (h : ∀ e > d, P.Close Q e) : P.Close Q d := by
  have ha : ∀ᶠ e in 𝓝[>] d, P.Close Q e := eventually_mem_nhdsWithin.mono fun e => h e
  have f : Tendsto Real.exp (𝓝[>] d) (𝓝 (Real.exp d)) :=
    Real.continuous_exp.continuousWithinAt
  exact
    { nonneg := ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        (ha.mono fun _ k => k.nonneg)
      disp := disp_of_forall fun e lt => (h e lt).disp
      mass := fun X => ge_of_tendsto (f.mul_const _) (ha.mono fun _ k => k.mass X)
      error := fun X => ge_of_tendsto ((f.sub_const 1).mul_const _) (ha.mono fun _ k => k.error X)
      mass' := fun X => ge_of_tendsto (f.mul_const _) (ha.mono fun _ k => k.mass' X)
      error' := fun X => ge_of_tendsto ((f.sub_const 1).mul_const _) (ha.mono fun _ k => k.error' X) }

lemma close_of_edist_lt (h : edist P Q < ENNReal.ofReal d) : P.Close Q d := by
  obtain ⟨a, ha, had⟩ := edist_lt_iff.mp h
  exact ha.mono (le_of_not_gt fun gt => had.not_ge (ENNReal.ofReal_le_ofReal gt.le))

lemma close_of_edist_le (hd : 0 ≤ d) (h : edist P Q ≤ ENNReal.ofReal d) : P.Close Q d :=
  close_of_forall fun _ gt => close_of_edist_lt (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (hd.trans_lt gt)).mpr gt))

lemma Close.eq_zero (h : P.Close Q 0) : P = Q := by
  apply h.disp.eq zero_le_one
  funext X
  exact (sub_eq_zero.mp (by simpa using h.error X)).symm

noncomputable instance (priority := 100) : EMetricSpace (Price C) where
  toPseudoEMetricSpace := inferInstance
  eq_of_edist_eq_zero h := (close_of_edist_le le_rfl (by simp [h])).eq_zero

lemma tendsto_iff {S : Type*} {p : S → Price C} {l : Filter S} :
    Tendsto p l (𝓝 P) ↔ ∀ d > 0, ∀ᶠ x in l, P.Close (p x) d := by
  rw [EMetric.tendsto_nhds]
  constructor
  · intro h d hd
    exact (h _ (ENNReal.ofReal_pos.mpr hd)).mono fun _ k => (close_of_edist_lt k).symm
  · intro h r hr
    obtain ⟨d, -, hd, lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
    exact (h d (ENNReal.ofReal_pos.mp hd)).mono fun _ k => k.symm.edist_le.trans_lt lt

lemma eventually_close (P : Price C) (hd : 0 < d) : ∀ᶠ Q in 𝓝 P, P.Close Q d :=
  tendsto_iff.mp tendsto_id _ hd

lemma Close.abs_mass (h : P.Close Q d) (X : C) :
    |Q.mass X - P.mass X| ≤ (Real.exp d - 1) * P.mass X := by
  have e := sub_nonneg.mpr (Real.one_le_exp h.nonneg)
  rw [abs_le]
  constructor
  · rcases le_total (P.mass X) (Q.mass X) with le | le
    · exact (neg_nonpos.mpr (mul_nonneg e (P.mass_nonneg _))).trans (sub_nonneg.mpr le)
    · linarith [mul_le_mul_of_nonneg_left le e, h.mass' X]
  · linarith [h.mass X]

private lemma exp_small (hε : 0 < ε) (m : ℝ) : ∃ d > 0, (Real.exp d - 1)*m < ε := by
  have t : Tendsto (fun d => (Real.exp d - 1)*m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (show ContinuousWithinAt
      (fun d => (Real.exp d - 1)*m) (Set.Ioi 0) 0 by fun_prop).tendsto
  exact (eventually_mem_nhdsWithin.and (t.eventually (gt_mem_nhds hε))).exists

@[fun_prop]
lemma continuous_mass (X : C) : Continuous (fun P : Price C => P.mass X) := by
  rw [continuous_iff_continuousAt]
  intro P
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, lt⟩ := exp_small hε (P.mass X)
  filter_upwards [P.eventually_close hd] with Q h
  rw [Real.dist_eq]
  exact (h.abs_mass X).trans_lt lt

@[fun_prop]
lemma continuous_Z (X : C) : Continuous (fun P : Price C => P.Z X) := by
  rw [continuous_iff_continuousAt]
  intro P
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, lt⟩ := exp_small hε (P.mass X)
  filter_upwards [P.eventually_close hd] with Q h
  rw [dist_eq_norm]
  exact (h.error X).trans_lt lt

end OAI.NumberTheory.Langlands.Price
