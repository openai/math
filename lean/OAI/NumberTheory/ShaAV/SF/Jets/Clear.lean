module

public import OAI.NumberTheory.ShaAV.SF.Jets.Schedule
public import OAI.NumberTheory.ShaAV.SF.Jets.Table
public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.RankCircuits.Place.Complete

/-!
# Graded clearing and localization

Use the schedule to clear the matrix by row and column multipliers
depending only on the degree. Balanced scalars in fractional ideals
are supplied by the RankCircuits place API. The inverses of these
multipliers also have controlled joint height, since each degree
contributes only bounded excess to the budget for inverses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.RankCircuits.Divisor Real Matrix

variable {K : Amb} [NumberField K] {ι : Type} {j k : ℕ}

namespace Schedule

def overhead (K : Amb) [NumberField K] : ℝ := |adelicCost K|

lemma overhead_nn : 0 ≤ overhead K := abs_nonneg _

def twist (D : OAI.NumberTheory.RankCircuits.Divisor K) : OAI.NumberTheory.RankCircuits.Divisor K := arch (D.deg + overhead K) - D

lemma deg_twist (D : OAI.NumberTheory.RankCircuits.Divisor K) : (twist D).deg = overhead K := by simp [twist]

lemma can_pay (D : OAI.NumberTheory.RankCircuits.Divisor K) : ∃ x : K, x ≠ 0 ∧ (twist D).Cost x := by
  letI := OAI.NumberTheory.RankCircuits.placeAPI
  exact (twist D).small (by rw [deg_twist]; exact le_abs_self _)

def pay (D : OAI.NumberTheory.RankCircuits.Divisor K) : K := (can_pay D).choose

lemma pay_ne (D : OAI.NumberTheory.RankCircuits.Divisor K) : pay D ≠ 0 := (can_pay D).choose_spec.1

lemma pay_cost (D : OAI.NumberTheory.RankCircuits.Divisor K) : (twist D).Cost (pay D) := (can_pay D).choose_spec.2

section
variable (p : ι → Fin k) [DecidableEq ι] (D : Fin k → OAI.NumberTheory.RankCircuits.Divisor K)

def diagPay := diagonal (fun x => pay (D (p x)))

def diagDebt := diagonal (fun x => (pay (D (p x)))⁻¹)

lemma pay_debt [Fintype ι] : diagPay p D * diagDebt p D = 1 := by
  simp [diagPay,diagDebt,diagonal_mul_diagonal,pay_ne,diagonal_one]

lemma debt_pay [Fintype ι] : diagDebt p D * diagPay p D = 1 := by
  simp [diagPay,diagDebt,diagonal_mul_diagonal,pay_ne,diagonal_one]

lemma diag_unit [Fintype ι] : IsUnit (diagPay p D) :=
  IsUnit.of_mul_eq_one _ (pay_debt p D)

lemma debt_scaling [Fintype ι] {E : OAI.NumberTheory.RankCircuits.Divisor K}
    (hn : 0 ≤ E) (h : ∀ i, -E ≤ D i ∧ D i ≤ E)
    {b : ℝ} (hb : 2 * E.deg + k * overhead K ≤ b) :
    Scaling b (diagDebt p D) := by
  refine ⟨IsUnit.of_mul_eq_one _ (debt_pay p D),?_,isDiag_diagonal _⟩
  let extra i := twist (D i) - prin (pay (D i))
  have he i : 0 ≤ extra i := sub_nonneg.mpr ((cost_iff (pay_ne _)).mp (pay_cost _))
  let F := E + arch E.deg + ∑ i, extra i
  have hF : 0 ≤ F := add_nonneg (add_nonneg hn
    (by simpa using arch_mono (deg_mono hn))) (Finset.sum_nonneg (fun i _ => he i))
  refine ⟨_,WFinite.place F.cofinite,fun _ => hF _,?_,fun w x y => ?_⟩
  · rw [asum_spec K _ F.cofinite, ← deg_def]
    simpa [F,extra,deg_twist,two_mul] using hb
  rw [← place_abs,diagDebt,diagonal_apply]
  split
  case isFalse => exact cost_zero _ _
  let i := p x
  apply (cost_prin _).mono _ _
  rw [prin_inv,show -prin (pay (D i)) =
    D i + arch (-((D i).deg + overhead K)) + extra i by
      unfold extra twist
      rw [map_neg]
      abel]
  refine add_le_add (add_le_add (h i).2 (arch_mono ?_))
    (Finset.single_le_sum (fun i _ => he i) (Finset.mem_univ _))
  have hi := deg_mono (h i).1
  rw [deg_neg] at hi
  linarith only [hi,overhead_nn (K := K)]

end

variable {p : ι → Fin k} {M : Matrix ι ι K} {B H : ℝ}
    [DecidableEq ι] [Fintype ι] (S : Schedule j p M B H)

def clear := diagPay p S.row * M * diagPay p S.col

lemma clear_apply (x y) :
    S.clear x y = pay (S.row (p x)) * M x y * pay (S.col (p y)) := by
  simp [clear,diagPay]

lemma clear_unit (h : IsUnit M) : IsUnit S.clear :=
  ((diag_unit ..).mul h).mul (diag_unit ..)

lemma clear_ordered (h : Ordered p M) : Ordered p S.clear := by
  intro x y hne
  apply h
  rintro hz
  simp [S.clear_apply,hz] at hne

lemma scaling {b : ℝ}
    (hb : 2 * (((j : ℝ) + k) * B + H) + k * overhead K ≤ b) :
    ∃ L R, Scaling b L ∧ Scaling b R ∧ M = L * S.clear * R := by
  have he : 2 * S.cap.deg + k * overhead K ≤ b := by linarith only [hb,S.cap_deg]
  refine ⟨_,_,debt_scaling p _ S.cap_nonneg S.cap_row he,
    debt_scaling p _ S.cap_nonneg S.cap_col he,?_⟩
  rw [clear,← mul_assoc,← mul_assoc,debt_pay,one_mul,mul_assoc,pay_debt,mul_one]

lemma clear_cost (x y) :
    (arch ((S.row (p x) + S.col (p y)).deg + 2 * overhead K)).Cost (S.clear x y) := by
  rw [clear_apply]
  apply (((pay_cost _).mul (S.cost x y)).mul (pay_cost _)).mono
  rw [twist,twist,deg_add,two_mul]
  simp only [map_add]
  exact le_of_eq (by abel)

lemma integral (x y) : IsIntegral ℤ (S.clear x y) :=
  (cost_arch.mp (S.clear_cost x y)).1

lemma bound (ho : Ordered p M) {b : ℝ} (hb : B ≤ b)
    (h : 2 * H + 2 * overhead K ≤ j * (b - B)) (x y) (v : Arch K) :
    ‖v (S.clear x y)‖ ≤ exp (((j : ℝ) + (p y).val - (p x).val) * b) := by
  rcases eq_or_ne (S.clear x y) 0 with hz|hz
  · simp [hz,exp_nonneg]
  apply ((cost_arch.mp (S.clear_cost x y)).2 v).trans
  have hle := S.clear_ordered ho x y hz
  have h₁ : ((p x).val : ℝ) ≤ (p y).val := by exact_mod_cast hle
  rw [exp_le_exp]
  linarith only [h,S.deg _ _ hle,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hb)]

variable {u : ParamV} [IsGalois ℚ K] {A : ArenaV u K} {d : ℕ}

open Classical in
lemma localizes {N : Matrix ι ι ℂ} (hc : Copy M N)
    {point : ι → u.Grid d} {t ε τ τ' R}
    (hl : Localized A j (fun x => (p x).val) point t ε τ R N)
    (h : 2 * (((j : ℝ) + k) * B + H) + 2 * overhead K ≤ τ - τ') :
    LocalizesV A point t ε τ' R S.clear := by
  intro v
  obtain ⟨a,ha,hv⟩ := S.rate v
  obtain ⟨e,he,hl⟩ := hl v
  have em x y : e (N x y) = v (M x y) := by rw [← hc x y,he]
  obtain ⟨src,dst,h0,hs,hd,F,hF,hl⟩ := hl a ha (fun x y => by
    rw [em,hv]; exact S.cost x y (.arch v))
  let r x := v (pay (S.row (p x)))
  let c y := v (pay (S.col (p y)))
  refine ⟨src,dst,h0,hs,hd,diagonal r * F * diagonal c,?_,fun x y => ?_⟩
  · exact (Nat.cast_le.mpr ((rank_mul_le_left ..).trans (rank_mul_le_right ..))).trans hF
  specialize hl x y
  rw [em,hv] at hl
  let err := (if dst (point x) = src (point y) then 0 else v (M x y)) - F x y
  suffices ‖r x * err * c y‖ ≤ exp (-τ') by
    simpa [r,c,err,clear_apply,mul_sub,sub_mul,mul_ite,ite_mul] using this
  rw [norm_mul,norm_mul]
  have hr : ‖r x‖ ≤ exp ((twist (S.row (p x))) (.arch v)) := pay_cost _ (.arch v)
  have hcy : ‖c y‖ ≤ exp ((twist (S.col (p y))) (.arch v)) := pay_cost _ (.arch v)
  apply (mul_le_mul (mul_le_mul hr hl (norm_nonneg _) (exp_nonneg _))
    hcy (norm_nonneg _) (by positivity)).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  simp only [twist,OAI.NumberTheory.RankCircuits.Divisor.sub_apply,OAI.NumberTheory.RankCircuits.Divisor.add_apply,arch_arch]
  linarith only [deg_mono (S.cap_row (p x)).2,deg_mono (S.cap_col (p y)).2,S.cap_deg,h]

end Schedule
end OAI.NumberTheory.ShaFiniteness.Jets.Raw
