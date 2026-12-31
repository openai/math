module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Program
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Seal
import OAI.NumberTheory.Langlands.Body.BodyComap
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Level
import OAI.ArithmeticGeometry.Langlands.Packing

/-! Volumes, capacity, and the bounded prefix scale. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Analysis.Langlands ArithmeticGeometry.Langlands

open NumberField

section
variable {W V : Type} [AddCommGroup W] [AddCommGroup V] [Finite W] [Finite V]
variable {f : W →+ V} (hf : Function.Surjective f)
include hf

lemma covol_comap (B : Body V) : covol (B.comap f) = covol B := by
  unfold covol
  rw [B.vol_comap hf]
  abel

lemma covol_ker : covol (Body.subgroup f.ker) = Real.log (Nat.card V) := by
  change covol ((0 : Body V).comap f) = _
  rw [covol_comap hf, covol, Body.vol_zero, sub_zero]

lemma covol_add_ker (A : Body W) :
    covol (Body.subgroup f.ker + A) = covol (A.push f) := by
  change covol ((0 : Body V).comap f + A) = _
  rw [add_comm, ← Body.comap_push_add, add_zero, covol_comap hf]

end

lemma log_card_nonneg (α : Type) [Finite α] [Nonempty α] :
    0 ≤ Real.log (Nat.card α) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)

section
variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K)

/-- Scalar entropy per digit. -/
def pitch : ℝ := Module.finrank ℚ E * Real.log c.base

lemma pitch_pos : 0 < pitch c :=
  mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (Real.log_pos c.one_lt_base)

lemma pitch_card (n : ℕ) : Real.log (Nat.card (Word K n)) = pitch c * n := by
  rw [c.card, Real.log_pow, Real.log_pow, pitch]
  ring

end

namespace Dial

variable (d : Dial)

/-- Normalized snapped value at single-word rate. -/
def cost : (ℕ → ℝ) →+ H where
  toFun f := sn (d.rate * f)
  map_zero' := by simp
  map_add' x y := by rw [mul_add, map_add]

lemma cost_mono : Monotone d.cost := fun _ _ h =>
  sn_mono (fun _ => mul_le_mul_of_nonneg_left (h _) (d.rate_pos _).le)

lemma cost_lin (C : ℝ) : d.cost (fun j => C * d.n j) = U.std C := by
  rw [← sn_const]
  apply congrArg sn
  funext j
  rw [Pi.mul_apply, mul_left_comm, d.rate_mul, mul_one]

lemma cost_limited {f} (hf : 0 ≤ f) (C : ℝ) (h : ∀ n, f n ≤ C * d.n n) :
    Limited (d.cost f) := by
  apply (limited_std C).of_le (by rw [← map_zero d.cost]; exact d.cost_mono hf)
  rw [← d.cost_lin]
  exact d.cost_mono h

lemma cost_nat_mul (k : ℕ) (f) : d.cost (fun n => k * f n) = k * d.cost f := by
  rw [← nsmul_eq_mul, ← map_nsmul]
  exact congrArg d.cost (funext fun n => (nsmul_eq_mul ..).symm)

end Dial

variable {S : Spindle} {d : Dial}

lemma Reel.short_surjective (e : Reel S) : Function.Surjective e.short :=
  applyEach_surjective _ e.lo.surjective

lemma Reel.pref_surjective (e : Reel S) : Function.Surjective e.pref :=
  applyEach_surjective _ e.hi.surjective

namespace Tape
variable (t : Tape S d)

def low (n) := Real.log (Nat.card (Word S.K (t n).o))
def high (n) := Real.log (Nat.card (Word S.K (t n).p))

lemma bound_high : ∃ c : ℝ, 0 < c ∧ ∀ n, t.high n ≤ c * d.n n := by
  obtain ⟨c,h⟩ := t.bound
  refine ⟨pitch S.c * max 1 c, mul_pos (pitch_pos _) (lt_max_of_lt_left zero_lt_one), fun n => ?_⟩
  rw [high, pitch_card S.c, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h n).trans (mul_le_mul_of_nonneg_right
    (le_max_right ..) (Nat.cast_nonneg _))) (pitch_pos _).le

lemma low_nonneg (n) : 0 ≤ t.low n := log_card_nonneg _
lemma low_high : t.low ≤ t.high := fun n => by
  rw [low, high, pitch_card S.c, pitch_card S.c]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (t n).le) (pitch_pos _).le

lemma limited_high : Limited (d.cost t.high) := by
  obtain ⟨c,-,hc⟩ := t.bound_high
  exact d.cost_limited (fun _ => log_card_nonneg _) c hc

lemma limited_low : Limited (d.cost t.low) := by
  apply t.limited_high.of_le _ (d.cost_mono t.low_high)
  rw [← map_zero d.cost]
  exact d.cost_mono t.low_nonneg

lemma weight_short : weight t.short = Fintype.card S.ι * d.cost t.low := by
  rw [← d.cost_nat_mul]
  change d.cost _ = _
  apply congrArg d.cost
  funext n
  change covol (Body.subgroup (t n).short.toAddMonoidHom.ker) = _
  rw [covol_ker (t n).short_surjective, log_card_fun, Nat.card_eq_fintype_card]
  rfl

lemma weight_pref : weight t.pref = Fintype.card S.ι * d.cost t.high := by
  rw [← d.cost_nat_mul]
  change d.cost _ = _
  apply congrArg d.cost
  funext n
  change covol (Body.subgroup (t n).pref.toAddMonoidHom.ker) = _
  rw [covol_ker (t n).pref_surjective, log_card_fun, Nat.card_eq_fintype_card]
  rfl

variable {I : Tags} {T : Tube.{0}}

lemma bd_pref (X : Sheet T t.paper I) : Bd (X.flag t.pref) := by
  apply X.bd_flag
  rw [t.weight_pref]
  refine Limited.mul (limited_iff.mpr ⟨Fintype.card S.ι, ?_⟩) t.limited_high
  rw [abs_of_nonneg (Nat.cast_nonneg _)]

lemma bd_flag (X : Sheet T t.paper I) {R : Kernel t.pad} (h : t.pref ≤ R) :
    Bd (X.flag R) := by
  rw [bd_iff]
  apply (bd_iff.mp (t.bd_pref X)).of_le (pr_nonneg _)
  rw [X.flag_diag, X.flag_diag, ← X.level_blanket, ← X.level_blanket]
  exact X.level_antitone (fun n _ _ hx => h n hx)

lemma bd_due (X : Sheet T t.paper I) (a : ℕ) : Bd ((t.fee a).due X) :=
  (t.bd_flag X t.pref_base).add
    ((t.bd_flag X (t.pref_base.trans t.base_reserve)).smul a)

end Tape
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
