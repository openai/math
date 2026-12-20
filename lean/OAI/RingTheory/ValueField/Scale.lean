module

public import Mathlib.Data.EReal.Basic
public import OAI.RingTheory.ValueField.Ultrapower
public import Mathlib.Algebra.Order.Module.Archimedean
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coarsening values at a scale

We choose `aboveScale R` to remove variations of size O(R), `scaleCoefficient R` to read off a
real coefficient at positive scale R, and `atScale R` to remove variations
o(R) while retaining the real part. The projections need not be canonical.
For R = 0 both projections retain all information.
-/

noncomputable section

open ArchimedeanClass

namespace OAI.RingTheory.ValueField

variable {R x y : ValueField}

public section

/-- Bounded with respect to the scale. -/
@[expose] def BigO (R x : ValueField) : Prop := mk R ≤ mk x

/-- Infinitesimal with respect to the scale (only zero when scale is zero). -/
@[expose] def SmallO (R x : ValueField) : Prop := mk R < mk x ∨ x = 0

theorem bigO_iff :
    BigO R x ↔ ∃ n : ℕ, |x| ≤ n • |R| := mk_le_mk

theorem smallO_iff (h : R ≠ 0) :
    SmallO R x ↔ ∀ n : ℕ, n • |x| < |R| := by
  rw [← mk_lt_mk]
  exact ⟨fun hx => hx.elim id (by rintro rfl; simpa [lt_top_iff_ne_top] using h), .inl⟩

private theorem exists_aboveScale (R : ValueField) :
    ∃ p : ValueField →ₗ[ℝ] ValueField, (∀ x, BigO R (x - p x)) ∧
      (∀ x, p x = 0 ↔ BigO R x) := by
  let S : Submodule ℝ ValueField :=
    { carrier := {x | BigO R x}
      zero_mem' := show mk R ≤ ⊤ from le_top
      add_mem' := fun {x y} hx hy => show mk R ≤ mk (x + y) from
        le_trans (le_min hx hy) (min_le_mk_add _ _)
      smul_mem' := fun r x hx => le_trans (show mk R ≤ mk x from hx) (mk_le_mk_smul x r) }
  obtain ⟨q, hq⟩ := S.exists_isCompl
  exact ⟨q.projection _ hq.symm, Submodule.sub_projection_mem hq.symm,
    fun _ => Submodule.projection_apply_eq_zero_iff hq.symm⟩

private def aboveScaleLinear (R : ValueField) := (exists_aboveScale R).choose

private theorem aboveScaleLinear_mono (R : ValueField) : Monotone (aboveScaleLinear R) := by
  suffices h : ∀ x, 0 ≤ x → 0 ≤ aboveScaleLinear R x by
    intro a b hab
    simpa only [map_sub, sub_nonneg] using h _ (sub_nonneg.mpr hab)
  intro x hx
  by_contra! h
  have le : x ≤ x - aboveScaleLinear R x := by simpa using h.le
  have he : BigO R x :=
    le_trans ((exists_aboveScale R).choose_spec.1 x) (mk_antitoneOn hx (hx.trans le) le)
  exact h.ne (((exists_aboveScale R).choose_spec.2 x).mpr he)

/-- Remove values of size `O(R)`. -/
def aboveScale (R : ValueField) : ValueField →+o ValueField :=
  ⟨(aboveScaleLinear R).toAddMonoidHom, aboveScaleLinear_mono R⟩

theorem aboveScale_eq_zero : aboveScale R x = 0 ↔ BigO R x :=
  (exists_aboveScale R).choose_spec.2 x

theorem bigO_sub_aboveScale (R x : ValueField) : BigO R (x - aboveScale R x) :=
  (exists_aboveScale R).choose_spec.1 x

@[simp] theorem aboveScale_smul (R : ValueField) (r : ℝ) (x : ValueField) :
    aboveScale R (r • x) = r • aboveScale R x :=
  map_smul (aboveScaleLinear R) r x

@[simp] theorem aboveScale_aboveScale (R x : ValueField) :
    aboveScale R (aboveScale R x) = aboveScale R x := by
  have h := aboveScale_eq_zero.mpr (bigO_sub_aboveScale R x)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

private def inc : ℝ →+*o ValueField :=
  ⟨algebraMap ℝ ValueField, algebraMap_mono _⟩

private theorem finite_residual (R x : ValueField) :
    0 ≤ mk ((x - aboveScale R x) / R) := by
  by_cases h : R = 0
  · simp [h]
  rw [← add_le_add_iff_left_of_ne_top (show mk R ≠ ⊤ by simpa),
    zero_add, ← mk_mul, div_mul_cancel₀ _ h]
  exact bigO_sub_aboveScale R x

/-- Real coefficient at scale `R`, extending standard part on `O(R)` in
units of `R` and zero on the chosen complement. -/
def scaleCoefficient (R : ValueField) : ValueField →ₗ[ℝ] ℝ where
  toFun x := stdPart ((x - aboveScale R x) / R)
  map_add' x y := by
    rw [map_add, add_sub_add_comm, add_div,
      stdPart_add (finite_residual _ _) (finite_residual _ _)]
  map_smul' r x := by
    rw [aboveScale_smul, ← smul_sub, Algebra.smul_def, mul_div_assoc]
    change stdPart (inc r * _) = r * _
    rw [stdPart_mul (mk_map_nonneg_of_archimedean _ _) (finite_residual _ _),
      stdPart_map_real]

private theorem scaleCoefficient_eq (R x : ValueField) :
    scaleCoefficient R x = stdPart ((x - aboveScale R x) / R) := rfl

@[simp] theorem aboveScale_self (R : ValueField) : aboveScale R R = 0 :=
  aboveScale_eq_zero.mpr (le_refl (mk R))

@[simp] theorem scaleCoefficient_self (h : R ≠ 0) : scaleCoefficient R R = 1 := by
  simp [scaleCoefficient_eq, h]

@[simp] theorem scaleCoefficient_zero_apply (x : ValueField) : scaleCoefficient 0 x = 0 := by
  simp [scaleCoefficient_eq]

@[simp] theorem scaleCoefficient_aboveScale (R x : ValueField) : scaleCoefficient R (aboveScale R x) = 0 := by
  simp [scaleCoefficient_eq]

theorem SmallO.bigO (h : SmallO R x) : BigO R x := by
  rcases h with h | rfl
  · exact h.le
  · exact le_top (α := ArchimedeanClass ValueField)

theorem smallO_iff_zero :
    SmallO R x ↔ aboveScale R x = 0 ∧ scaleCoefficient R x = 0 := by
  by_cases hb : aboveScale R x = 0
  · rw [scaleCoefficient_eq, stdPart_eq_zero, and_iff_right hb]
    have hf := finite_residual R x
    have hx := aboveScale_eq_zero.mp hb
    rw [hb, sub_zero] at hf ⊢
    by_cases h : R = 0
    · subst R
      have : x = 0 := by simpa [BigO] using hx
      simp [SmallO, this]
    rw [ne_comm, ← hf.lt_iff_ne,
      ← add_lt_add_iff_left_of_ne_top (show mk R ≠ ⊤ by simpa),
      zero_add, ← mk_mul, div_mul_cancel₀ _ h,
      smallO_iff h, mk_lt_mk]
  · exact iff_of_false (fun h => hb (aboveScale_eq_zero.mpr h.bigO)) (fun h => hb h.1)

private def atScaleFn (R : ValueField) : ValueField →+ ValueField where
  toFun x := aboveScale R x + scaleCoefficient R x • R
  map_zero' := by simp
  map_add' := by intros; rw [map_add, map_add, add_smul, add_add_add_comm]

private theorem aboveScale_atScaleFn (R x : ValueField) : aboveScale R (atScaleFn R x) = aboveScale R x := by
  simp [atScaleFn]

private theorem scaleCoefficient_atScaleFn (R x : ValueField) :
    scaleCoefficient R (atScaleFn R x) = scaleCoefficient R x := by
  by_cases h : R = 0
  · simp [h]
  simp [atScaleFn, scaleCoefficient_self h]

private theorem smallO_sub (R x : ValueField) : SmallO R (x - atScaleFn R x) := by
  rw [smallO_iff_zero]
  simp [aboveScale_atScaleFn, scaleCoefficient_atScaleFn]

private theorem atScaleFn_mono (R : ValueField) : Monotone (atScaleFn R) := by
  suffices h : ∀ x, 0 ≤ x → 0 ≤ atScaleFn R x by
    intro a b hab
    simpa only [map_sub, sub_nonneg] using h _ (sub_nonneg.mpr hab)
  intro x hx
  by_contra! h
  have le : x < x - atScaleFn R x := by simpa [lt_sub_iff_add_lt] using h
  have pos := hx.trans_lt le
  have hs := (smallO_sub R x).resolve_right pos.ne'
  obtain ⟨hb, hs⟩ := smallO_iff_zero.mp
    (Or.inl (hs.trans_le (mk_antitoneOn hx pos.le le.le)))
  simp [atScaleFn, hb, hs] at h

/-- Remove values of size `o(R)`. -/
def atScale (R : ValueField) : ValueField →+o ValueField :=
  ⟨atScaleFn R, atScaleFn_mono R⟩

theorem atScale_apply (R x : ValueField) :
    atScale R x = aboveScale R x + scaleCoefficient R x • R := by
  change atScaleFn R x = _
  simp [atScaleFn]

@[simp] theorem atScale_self (R : ValueField) : atScale R R = R := by
  by_cases h : R = 0
  · simp [h]
  simp [atScale_apply, h]

@[simp] theorem atScale_smul (R : ValueField) (r : ℝ) (x : ValueField) :
    atScale R (r • x) = r • atScale R x := by
  rw [atScale_apply, atScale_apply, aboveScale_smul, map_smul, smul_add, smul_assoc]

@[simp] theorem aboveScale_atScale (R x : ValueField) : aboveScale R (atScale R x) = aboveScale R x :=
  aboveScale_atScaleFn R x

@[simp] theorem scaleCoefficient_atScale (R x : ValueField) :
    scaleCoefficient R (atScale R x) = scaleCoefficient R x :=
  scaleCoefficient_atScaleFn R x

@[simp] theorem atScale_aboveScale (R x : ValueField) : atScale R (aboveScale R x) = aboveScale R x := by
  simp [atScale_apply]

@[simp] theorem atScale_atScale (R x : ValueField) : atScale R (atScale R x) = atScale R x := by
  rw [atScale_apply, aboveScale_atScale, scaleCoefficient_atScale]
  exact (atScale_apply ..).symm

theorem atScale_eq_zero : atScale R x = 0 ↔ SmallO R x := by
  rw [smallO_iff_zero]
  constructor
  · intro h
    simp [← aboveScale_atScale R x, ← scaleCoefficient_atScale R x, h]
  · rintro ⟨hb, hs⟩
    simp [atScale_apply, hb, hs]

theorem smallO_sub_atScale (R x : ValueField) : SmallO R (x - atScale R x) :=
  smallO_sub R x

theorem aboveScale_mono (R : ValueField) : Monotone (aboveScale R) := (aboveScale R).monotone'

theorem atScale_mono (R : ValueField) : Monotone (atScale R) := (atScale R).monotone'

/-- The projection `aboveScale` compares values modulo `O(R)`. -/
theorem aboveScale_le_iff (hR : 0 ≤ R) :
    aboveScale R x ≤ aboveScale R y ↔ ∃ n : ℕ, x ≤ y + n • R := by
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · exact ⟨0, by simpa using ((aboveScale_mono R).reflect_lt h).le⟩
    · rw [← sub_eq_zero, ← map_sub, aboveScale_eq_zero, bigO_iff, abs_of_nonneg hR] at h
      obtain ⟨n, hn⟩ := h
      exact ⟨n, sub_le_iff_le_add'.mp ((le_abs_self _).trans hn)⟩
  · rintro ⟨n, hn⟩
    simpa only [map_add, map_nsmul, aboveScale_self, smul_zero, add_zero] using aboveScale_mono R hn

theorem aboveScale_lt_iff (hR : 0 ≤ R) :
    aboveScale R x < aboveScale R y ↔ ∀ n : ℕ, x + n • R < y := by
  simp [← not_le, aboveScale_le_iff hR]

theorem atScale_le_iff_scaleCoefficient (hR : 0 < R) (h : aboveScale R x = aboveScale R y) :
    atScale R x ≤ atScale R y ↔ scaleCoefficient R x ≤ scaleCoefficient R y := by
  rw [atScale_apply, atScale_apply, h, add_le_add_iff_left,
    smul_le_smul_iff_of_pos_right hR]

theorem atScale_lt_iff_scaleCoefficient (hR : 0 < R) (h : aboveScale R x = aboveScale R y) :
    atScale R x < atScale R y ↔ scaleCoefficient R x < scaleCoefficient R y := by
  rw [← not_le, atScale_le_iff_scaleCoefficient hR h.symm, not_le]

theorem atScale_lt_iff (hR : 0 < R) :
    atScale R x < atScale R y ↔ ∃ q : ℚ, 0 < q ∧ x + q • R < y := by
  constructor
  · intro h
    have hle : aboveScale R x ≤ aboveScale R y := by simpa using aboveScale_mono R h.le
    rcases hle.lt_or_eq with hb | hb
    · exact ⟨1, one_pos, by simpa using (aboveScale_lt_iff hR.le).mp hb 1⟩
    · obtain ⟨q, hq, hlt⟩ :=
        exists_rat_btwn (sub_pos.mpr ((atScale_lt_iff_scaleCoefficient hR hb).mp h))
      refine ⟨q, by exact_mod_cast hq, (atScale_mono R).reflect_lt ?_⟩
      rw [atScale_lt_iff_scaleCoefficient hR
        (by rw [map_add, map_rat_smul, aboveScale_self, smul_zero, add_zero, hb])]
      rw [map_add, map_rat_smul, scaleCoefficient_self hR.ne', Rat.smul_def, mul_one]
      exact lt_sub_iff_add_lt'.mp hlt
  · rintro ⟨q, hq, h⟩
    have h' := atScale_mono R h.le
    rw [map_add, map_rat_smul, atScale_self] at h'
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (smul_pos hq hR)) h'

theorem atScale_le_iff (hR : 0 < R) :
    atScale R x ≤ atScale R y ↔ ∀ q : ℚ, 0 < q → x ≤ y + q • R := by
  simp [← not_lt, atScale_lt_iff hR]

/-- Relative extended-real size. At positive scale, the signed value in
units of `R` modulo `o(R)`, reporting signed infinity when unbounded.
At zero scale, zero or signed infinity. -/
def relativeSize (R x : ValueField) : EReal :=
  if aboveScale R x = 0 then scaleCoefficient R x
  else if 0 < aboveScale R x then ⊤ else ⊥

theorem relativeSize_eq_coe (h : aboveScale R x = 0) :
    relativeSize R x = ↑(scaleCoefficient R x) := ite_eq_left h

theorem relativeSize_eq_top : relativeSize R x = ⊤ ↔ 0 < aboveScale R x := by
  by_cases h : aboveScale R x = 0 <;> simp [relativeSize, h]

theorem relativeSize_eq_bot : relativeSize R x = ⊥ ↔ aboveScale R x < 0 := by
  rcases lt_trichotomy (aboveScale R x) 0 with h | h | h
  · simp [relativeSize, h, h.ne, h.not_gt]
  · simp [relativeSize, h]
  · simp [relativeSize, h, h.ne', h.not_gt]

@[simp] theorem relativeSize_zero (R : ValueField) : relativeSize R 0 = 0 := by
  simp [relativeSize]

theorem relativeSize_smul_self (h : R ≠ 0) (r : ℝ) : relativeSize R (r • R) = r := by
  simp [relativeSize, h]

theorem relativeSize_qsmul_self (h : R ≠ 0) (q : ℚ) : relativeSize R (q • R) = ((q : ℝ) : EReal) := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact relativeSize_smul_self h _

theorem relativeSize_le_of_atScale_le (hR : 0 ≤ R) (h : atScale R x ≤ atScale R y) :
    relativeSize R x ≤ relativeSize R y := by
  have hb : aboveScale R x ≤ aboveScale R y := by simpa using aboveScale_mono R h
  rcases lt_or_ge (aboveScale R x) 0 with hn|hn
  · rw [relativeSize_eq_bot.mpr hn]; exact bot_le
  rcases lt_or_ge 0 (aboveScale R y) with hp|hp
  · rw [relativeSize_eq_top.mpr hp]; exact le_top
  rw [relativeSize_eq_coe ((hb.trans hp).antisymm hn),
    relativeSize_eq_coe (hp.antisymm (hn.trans hb)), EReal.coe_le_coe_iff]
  rcases hR.eq_or_lt with h0|h0
  · simp [← h0]
  exact (atScale_le_iff_scaleCoefficient h0 (hb.antisymm (hp.trans hn))).mp h

theorem relativeSize_mono (hR : 0 ≤ R) : Monotone (relativeSize R) :=
  fun _ _ h => relativeSize_le_of_atScale_le hR (atScale_mono R h)

theorem atScale_lt_iff_relativeSize_pos (hR : 0 ≤ R) :
    atScale R x < atScale R y ↔ 0 < relativeSize R (y - x) := by
  rw [← sub_pos, ← map_sub]
  generalize y - x = z
  constructor
  · intro h
    have hb : 0 ≤ aboveScale R z := by simpa using aboveScale_mono R h.le
    rcases hb.eq_or_lt with he|hp
    · rw [atScale_apply, ← he, zero_add] at h
      rw [relativeSize_eq_coe he.symm, EReal.coe_pos]
      exact lt_of_not_ge fun h' => h.not_ge (smul_nonpos_of_nonpos_of_nonneg h' hR)
    · simp [relativeSize_eq_top.mpr hp]
  · contrapose!
    intro h
    rw [← relativeSize_zero R]
    exact relativeSize_le_of_atScale_le hR (by simpa using h)

variable {a : EReal}

theorem relativeSize_lt_iff (hR : 0 < R) :
    relativeSize R x < a ↔ ∃ q : ℚ, ((q : ℝ) : EReal) < a ∧ x < q • R := by
  constructor
  · intro h
    obtain ⟨q, hq, ha⟩ := EReal.exists_rat_btwn_of_lt h
    rw [← relativeSize_qsmul_self hR.ne'] at hq
    exact ⟨q, ha, (relativeSize_mono hR.le).reflect_lt hq⟩
  · rintro ⟨q, ha, hq⟩
    rw [← relativeSize_qsmul_self hR.ne'] at ha
    exact (relativeSize_mono hR.le hq.le).trans_lt ha

theorem lt_relativeSize_iff (hR : 0 < R) :
    a < relativeSize R x ↔ ∃ q : ℚ, a < ((q : ℝ) : EReal) ∧ q • R < x := by
  constructor
  · intro h
    obtain ⟨q, ha, hq⟩ := EReal.exists_rat_btwn_of_lt h
    rw [← relativeSize_qsmul_self hR.ne'] at hq
    exact ⟨q, ha, (relativeSize_mono hR.le).reflect_lt hq⟩
  · rintro ⟨q, ha, hq⟩
    rw [← relativeSize_qsmul_self hR.ne'] at ha
    exact ha.trans_le (relativeSize_mono hR.le hq.le)

end

end OAI.RingTheory.ValueField
