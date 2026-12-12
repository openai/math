module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Speed
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixMatrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Pairing
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Dial
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Defect

/-!
# Comparing dilates

*Arithmetic estimates* §E.6. As manuscript; compare also earlier Maxwell and shear calculus
(PeriodRelations), old work on SVD, etc.; credits throughout the series of files as always.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace MaxwellSpeed

open Matrix

lemma mix_mul {R : Type} [RCLike R] (ι : Type) [Fintype ι]
    {κ : Type} [Fintype κ] (g h : Matrix κ κ R) :
    mixMatrix ι (g * h) = mixMatrix ι g * mixMatrix ι h := by
  classical
  simp [mixMatrix_eq, ← mul_kronecker_mul]

abbrev Two := Matrix (Fin 2) (Fin 2) ℝ

section
variable (ι : Type)

def amp (g : Two) := Matrix.reindex (Rotor.slot ι) (Rotor.slot ι) (mixMatrix ι g)

lemma amp_mul [Fintype ι] (g h : Two) :
    amp ι (g * h) = amp ι g * amp ι h := by
  simp [amp, mix_mul, submatrix_mul_equiv]

variable [DecidableEq ι]

lemma amp_rows (a b c d : ℝ) :
    amp ι !![a, b; c, d] = fromBlocks (a • 1) (b • 1) (c • 1) (d • 1) :=
  Rotor.idx_two _

lemma amp_rotate [Fintype ι] {g : Two} (h : star g * g = 1) :
    star (amp ι g) * amp ι g = 1 := by
  rw [amp, star_eq_conjTranspose, reindex_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, ← star_eq_conjTranspose, Rotor.mix_rotate _ h,
    submatrix_one_equiv]

end

def turn (a b : ℝ) : Two := !![a, -b; b, a]

lemma turn_unit {a b : ℝ} (h : a^2 + b^2 = 1) :
    star (turn a b) * turn a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, mul_apply, star_eq_conjTranspose, Fin.sum_univ_two, one_apply] <;>
      nlinarith

lemma turn_div {a b r : ℝ} (hr : 0 < r) (h : r^2 = a^2 + b^2) :
    star (turn (a/r) (b/r)) * turn (a/r) (b/r) = 1 :=
  turn_unit (by field_simp; exact h.symm)

lemma normalized_rotate (ι : Type) [Fintype ι] [DecidableEq ι] :
    let g := (Real.sqrt 2)⁻¹ • Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-1) 1 (1 : Matrix ι ι ℝ)
    star g * g = 1 := by
  simpa [turn, amp_rows, fromBlocks_smul] using
    amp_rotate ι (turn_div (r := √2) (a := 1) (b := 1) (by positivity) (by norm_num))

-- Choose the section making grading a scaled rotation.
lemma pair_eq {a b r : ℝ} (hr : 0 < r) (h : r^2 = a^2 + b^2) :
    !![1, -1; b^2/r^2, 1 - b^2/r^2] * !![a, 0; 0, b] =
      !![r, 0; 0, a*b/r] * turn (a/r) (b/r) := by
  simp [turn]
  field_simp
  rw [h]
  ring_nf
  trivial

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}

section
variable [Fintype ι] [DecidableEq ι]

lemma fix_amp [MaxwellFacts] {x : StateSpace A t ι} (hx : x.RMaxwell)
    {g : Two} (h : star g * g = 1) :
    (x.tensor x).act (amp ι g) = x.tensor x := by
  rw [amp, Rotor.idx_two, hx.pair _ h]

lemma push [ActionFacts] {a b c d : Matrix ι ι ℝ} (e : a * b = c * d)
    (hc : c.det ≠ 0) (hd : d.det ≠ 0) (x : StateSpace A t ι) :
    (x.act b).act a = (x.act d).act c := by
  have h : a.det * b.det ≠ 0 := by rw [← det_mul, e, det_mul]; exact mul_ne_zero hc hd
  rw [← act_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), e, act_mul hc hd]

def levels (ι : Type) (s v : ℝ) :=
  fromBlocks (dialMatrix ι s) 0 0 (dialMatrix ι v)

omit [Digit] in
lemma levels_det (s v : ℝ) : (levels ι s v).det ≠ 0 := by simp [levels, dialMatrix_det_ne]

lemma both [ActionFacts] (x : StateSpace A t ι) (s v : ℝ) :
    (x.tensor x).act (levels ι s v) = (x.dial s).tensor (x.dial v) :=
  act_tensor (dialMatrix_det_ne _ _) (dialMatrix_det_ne _ _) _ _

end

variable [Finite ι] [ActionFacts] [MaxwellFacts] [ComparatorFacts] [GradeFacts]

lemma compare {x : StateSpace A t ι} (hx : x.RMaxwell) {s v r : ℝ} (hr : 0 < r)
    (h : r^2 = Real.exp s^2 + Real.exp v^2) :
    (x.dial s).lowOut (x.dial v) = x.dial (Real.log r) ∧
      (x.dial s).highOut (x.dial v) = x.dial (s + v - Real.log r) := by
  classical
  let := Fintype.ofFinite ι
  let B : Matrix ι ι ℝ := (Real.exp v^2 / r^2) • 1
  let R := turn (Real.exp s / r) (Real.exp v / r)
  have E :
      fromBlocks 1 (-1) B (1 - B) * levels ι s v =
        levels ι (Real.log r) (s + v - Real.log r) * amp ι R := by
    simpa only [neg_smul, zero_smul, one_smul, amp_mul, amp_rows, levels, dialMatrix_eq, B, R, Real.exp_log hr,
      Real.exp_sub, Real.exp_add, sub_smul] using congrArg (amp ι) (pair_eq hr h)
  obtain ⟨lo,hi⟩ := section_out (x.dial s) (x.dial v) B
  rw [← lo, ← hi, ← both, push E (levels_det _ _) (Rotor.nz (amp_rotate _ (turn_div hr h))),
    fix_amp hx (turn_div hr h), both, gradeQ_tensor, gradeK_tensor]
  exact ⟨rfl, rfl⟩

lemma RMaxwell_lowOut_dial {x : StateSpace A t ι} (hx : x.RMaxwell) (s v : ℝ) :
    (x.dial s).lowOut (x.dial v) = x.dial (Real.log √(Real.exp (2*s) + Real.exp (2*v))) := by
  refine (compare hx (by positivity) ?_).1
  rw [Real.sq_sqrt (by positivity)]
  simp only [two_mul, Real.exp_add, pow_two]

variable [DialFacts]

lemma selfCompare {x : StateSpace A t ι} (hx : x.RMaxwell) :
    x.lowOut x = x.dial (Real.log √2) ∧ x.highOut x = x.dial (-Real.log √2) := by
  simpa [dial_zero] using
    compare hx (s := 0) (v := 0) (r := √2) (by positivity) (by norm_num)

lemma RMaxwell_normalizedLow_self {x : StateSpace A t ι} (hx : x.RMaxwell) :
    x.normalizedLow x = x := by
  rw [normalizedLow, (selfCompare hx).1, ← dial_add, neg_add_cancel, dial_zero]

lemma RMaxwell_normalizedHigh_self {x : StateSpace A t ι} (hx : x.RMaxwell) :
    x.normalizedHigh x = x := by
  rw [normalizedHigh, (selfCompare hx).2, ← dial_add, add_neg_cancel, dial_zero]

variable [DefectFacts]

lemma RMaxwell_D_dial {x : StateSpace A t ι} (hx : x.RMaxwell) (h : x.Localized)
      (s v : ℝ) :
    ((x.dial s).D (x.dial v)).toReal =
      Nat.card ι * t.width * Real.log (√(Real.exp (2*s) + Real.exp (2*v)) / Real.exp s) := by
  rw [D_eq_length_low (localized_dial _ h) (localized_dial _ h),
    RMaxwell_lowOut_dial hx, length_dial _ h, length_dial _ h,
    Real.log_div (by positivity) (by positivity), Real.log_exp]
  ring

lemma RMaxwell_D_self {x : StateSpace A t ι} (hx : x.RMaxwell) (h : x.Localized) :
    (x.D x).toReal = Nat.card ι * t.width * Real.log 2 / 2 := by
  have e := RMaxwell_D_dial hx h 0 0
  norm_num [dial_zero] at e
  rw [e, Real.log_sqrt (by norm_num)]
  ring

end MaxwellSpeed

theorem PairingFacts.of_prerequisites [ActionFacts] [MaxwellFacts] [ComparatorFacts] [GradeFacts] [DialFacts] :
    PairingFacts where
  turn := MaxwellSpeed.normalized_rotate
  unnormalized := MaxwellSpeed.selfCompare

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
