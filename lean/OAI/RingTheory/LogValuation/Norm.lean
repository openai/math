module

public import OAI.RingTheory.LogValuation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Rank-one valuations

Pass between normed fields and real-valued logarithmic valuations.
`logNorm A` is defined more generally for rings with a multiplicative nonarchimedean norm.
-/

@[expose] public section

namespace OAI.RingTheory.LogValuation

noncomputable section

/-- Logarithm as an order isomorphism on nonnegative reals. -/
def logBot (x : ℝ) : WithBot ℝ :=
  if x = 0 then ⊥ else ↑(Real.log x)

/-- Exponential from negative infinity. -/
def expBot : WithBot ℝ → ℝ :=
  WithBot.recBotCoe 0 Real.exp

@[simp] theorem logBot_zero : logBot 0 = ⊥ := by simp [logBot]
theorem logBot_of_ne_zero {x : ℝ} (hx : x ≠ 0) : logBot x = Real.log x := ite_eq_right hx
@[simp] theorem logBot_one : logBot 1 = 0 := by simp [logBot]
@[simp] theorem expBot_bot : expBot ⊥ = 0 := rfl
@[simp] theorem expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl
@[simp] theorem expBot_zero : expBot 0 = 1 := Real.exp_zero

theorem expBot_strictMono : StrictMono expBot := by
  rintro (_ | x) (_ | y) h
  · exact (lt_irrefl _ h).elim
  · exact Real.exp_pos y
  · exact (not_lt.mpr bot_le h).elim
  · exact Real.exp_strictMono (WithBot.coe_lt_coe.mp h)

@[simp] theorem expBot_nonneg (x : WithBot ℝ) : 0 ≤ expBot x :=
  expBot_strictMono.monotone bot_le

@[simp] theorem expBot_le_expBot {x y} : expBot x ≤ expBot y ↔ x ≤ y :=
  expBot_strictMono.le_iff_le

@[simp] theorem expBot_lt_expBot {x y} : expBot x < expBot y ↔ x < y :=
  expBot_strictMono.lt_iff_lt

@[simp] theorem expBot_inj {x y} : expBot x = expBot y ↔ x = y :=
  expBot_strictMono.injective.eq_iff

@[simp] theorem expBot_logBot {x} (hx : 0 ≤ x) : expBot (logBot x) = x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [logBot_of_ne_zero hx.ne', expBot_coe, Real.exp_log hx]

@[simp] theorem logBot_expBot (x) : logBot (expBot x) = x :=
  expBot_inj.mp (expBot_logBot (expBot_nonneg x))

theorem expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  cases x <;> cases y <;> simp [← WithBot.coe_add, Real.exp_add]

theorem logBot_mul (x y : ℝ) : logBot (x * y) = logBot x + logBot y := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  rcases eq_or_ne y 0 with rfl|hy
  · simp
  rw [logBot_of_ne_zero (mul_ne_zero hx hy), logBot_of_ne_zero hx, logBot_of_ne_zero hy,
      Real.log_mul hx hy, WithBot.coe_add]

theorem logBot_le {x : ℝ} (hx : 0 ≤ x) {y} : logBot x ≤ y ↔ x ≤ expBot y := by
  rw [← expBot_le_expBot, expBot_logBot hx]

theorem le_logBot {x : ℝ} (hx : 0 ≤ x) {y} : y ≤ logBot x ↔ expBot y ≤ x := by
  rw [← expBot_le_expBot, expBot_logBot hx]

theorem logBot_lt {x : ℝ} (hx : 0 ≤ x) {y} : logBot x < y ↔ x < expBot y := by
  rw [← expBot_lt_expBot, expBot_logBot hx]

theorem lt_logBot {x : ℝ} (hx : 0 ≤ x) {y} : y < logBot x ↔ expBot y < x := by
  rw [← expBot_lt_expBot, expBot_logBot hx]

theorem logBot_eq {x : ℝ} (hx : 0 ≤ x) {y} : logBot x = y ↔ x = expBot y := by
  rw [← expBot_inj, expBot_logBot hx]

theorem eq_logBot {x : ℝ} (hx : 0 ≤ x) {y} : y = logBot x ↔ expBot y = x := by
  rw [← expBot_inj, expBot_logBot hx]

section Norm

variable (A : Type*) [SeminormedCommRing A] [NormOneClass A] [NormMulClass A]
  [IsUltrametricDist A]

/-- The log valuation corresponding to a multiplicative ultrametric norm. -/
def logNorm : LogValuation A ℝ where
  toFun x := logBot ‖x‖
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by simp [norm_mul, logBot_mul]
  map_add' x y := by
    rw [logBot_le (norm_nonneg _), expBot_strictMono.monotone.map_max,
      expBot_logBot (norm_nonneg _), expBot_logBot (norm_nonneg _)]
    exact IsUltrametricDist.norm_add_le_max _ _

variable {A}

theorem logNorm_apply (x : A) : logNorm A x = logBot ‖x‖ := rfl

@[simp] theorem expBot_logNorm (x : A) : expBot (logNorm A x) = ‖x‖ :=
  expBot_logBot (norm_nonneg _)

theorem logNorm_value (x : A) : (logNorm A).value x = Real.log ‖x‖ := by
  simp only [LogValuation.value, logNorm_apply, logBot]
  split_ifs <;> simp_all

theorem logNorm_le {x : A} {y} : logNorm A x ≤ y ↔ ‖x‖ ≤ expBot y :=
  logBot_le (norm_nonneg _)

theorem le_logNorm {x : A} {y} : y ≤ logNorm A x ↔ expBot y ≤ ‖x‖ :=
  le_logBot (norm_nonneg _)

theorem logNorm_lt {x : A} {y} : logNorm A x < y ↔ ‖x‖ < expBot y :=
  logBot_lt (norm_nonneg _)

theorem lt_logNorm {x : A} {y} : y < logNorm A x ↔ expBot y < ‖x‖ :=
  lt_logBot (norm_nonneg _)

theorem logNorm_eq {x : A} {y} : logNorm A x = y ↔ ‖x‖ = expBot y :=
  logBot_eq (norm_nonneg _)

theorem eq_logNorm {x : A} {y} : y = logNorm A x ↔ expBot y = ‖x‖ :=
  eq_logBot (norm_nonneg _)

end Norm

instance (A : Type*) [NormedCommRing A] [NormOneClass A] [NormMulClass A]
    [IsUltrametricDist A] : (logNorm A).Faithful where
  eq_bot_iff' := logNorm_eq.trans norm_eq_zero

theorem logNorm_of_ne_zero {A : Type*} [NormedCommRing A] [NormOneClass A] [NormMulClass A]
    [IsUltrametricDist A] {x : A} (h : x ≠ 0) : logNorm A x = ↑(Real.log ‖x‖) :=
  logBot_of_ne_zero (norm_ne_zero_iff.mpr h)

section Trivial

variable {k A : Type*} [Field k] [SeminormedCommRing A] [NormOneClass A] [NormMulClass A]
  [IsUltrametricDist A] [Algebra k A]

theorem logNorm_trivial_iff :
    (logNorm A).Trivial k ↔ ∀ c : k, c ≠ 0 → ‖algebraMap k A c‖ = 1 := by
  constructor
  · intro _ c hc
    simpa using logNorm_eq.mp ((logNorm A).trivial hc)
  · exact fun h => ⟨fun c hc => logNorm_eq.mpr (by simpa using h c hc)⟩

theorem norm_algebraMap_of_trivial [(logNorm A).Trivial k] {c : k} (hc : c ≠ 0) :
    ‖algebraMap k A c‖ = 1 :=
  logNorm_trivial_iff.mp inferInstance _ hc

end Trivial

section

variable {K : Type*} [Field K] (v : LogValuation K ℝ)

theorem isNonarchimedean_expBot : IsNonarchimedean (fun x => expBot (v x)) :=
  fun x y =>
    (expBot_strictMono.monotone (v.map_add x y)).trans_eq (expBot_strictMono.monotone.map_max)

/-- Exponentiate a log valuation. -/
def toAbsoluteValue : AbsoluteValue K ℝ where
  toFun x := expBot (v x)
  map_mul' x y := by rw [v.map_mul, expBot_add]
  nonneg' _ := expBot_nonneg _
  eq_zero' x := (expBot_inj (y := ⊥)).trans v.eq_bot_iff
  add_le' x y := (v.isNonarchimedean_expBot x y).trans (max_le
    (le_add_of_nonneg_right (expBot_nonneg _))
    (le_add_of_nonneg_left (expBot_nonneg _)))

/-- Equip the field with the corresponding norm.
Also use `v.ultrametric` and `v.logNorm_eq_self`. -/
abbrev toNormedField : NormedField K := v.toAbsoluteValue.toNormedField

theorem toNormedField_norm (x : K) :
    letI := v.toNormedField
    ‖x‖ = expBot (v x) := rfl

theorem ultrametric :
    letI := v.toNormedField
    IsUltrametricDist K := by
  let := v.toNormedField
  refine ⟨fun x y z => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel x y z]
  exact v.isNonarchimedean_expBot ..

theorem logNorm_eq_self :
    letI := v.toNormedField
    letI := v.ultrametric
    logNorm K = v := by
  ext
  exact logBot_expBot _

end

end

end OAI.RingTheory.LogValuation
