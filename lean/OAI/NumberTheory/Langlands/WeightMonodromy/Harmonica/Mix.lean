module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Chart
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Lanes

/-!
# Fire the lanes on the far high side
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real Filter

open Incidence.Packets

variable {L₀ L : GField} {le : L₀ ≤ L} {bad : Set (FinPlace ℚ)}
variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable {m : ℕ} {μ T q l : ℝ} (P : Chart le bad (m^2) μ T q l X)

variable {ν α : ℝ} {a : FinPlace ℚ → ℂ}
local notation "I" => Fin (m^2)
variable (lanes : Lanes α a (m^2) ν T q l)

@[expose] public section

/-- Far interval length. -/
def arc (m : ℕ) (μ : ℝ) := 2 * spanHalf (m^2) μ
def halo (m : ℕ) (ν : ℝ) := spanHalf (m^2) ν
def cap (α T q l : ℝ) := exp ((1/2 - α)*T - l - 100*q)

/-- The desired firing: before normalization, each lane value multiplied by arc. -/
def aim (j : P.far.I) (k : I) : ℂ := arc m μ * lanes.lane k (-(P.far.slope j))

def jitter (m : ℕ) (μ T q l M : ℝ) : ℝ :=
  arc m μ * exp (-T^2/2) * M +
  (arc m μ * farError T q l * (exp (-2*q) + 1) + exp (-2*q))

lemma arc_pos (hμ : 1 ≤ μ) : 0 < arc m μ := by
  unfold arc spanHalf
  have : 0 < μ := by linarith
  positivity

lemma aim_le (hμ : 1 ≤ μ) (j : P.far.I) (k : I) :
    ‖aim P lanes j k‖ ≤ arc m μ * cap α T q l := by
  rw [aim,norm_mul,Complex.norm_of_nonneg (arc_pos hμ).le]
  exact mul_le_mul_of_nonneg_left (lanes.bound ..) (arc_pos hμ).le

private def lag (i : Idx P.low) := -(P.low i.1).slope i.2

private lemma offset (i : Idx P.low) (hq : 0 ≤ q) : |lag P i| ≤ m^2+1 := by
  have hi : (i.1.val : ℝ) < m^2 := by exact_mod_cast i.1.isLt
  have b := abs_le.mp ((P.slope_low i.1 i.2).trans (exp_le_one_iff.mpr (by linarith)))
  rw [lag,abs_le]
  constructor <;> nlinarith

lemma distance (hμ : 1 ≤ μ) (hq : 0 ≤ q) (i : Idx P.low) (j : P.far.I) (hp : P.prob i j ≠ 0) :
    |log (P.prime i j).q - T| ≤ arc m μ := by
  have hi := abs_le.mp (offset P i hq)
  have hj := abs_le.mp (P.slope_far j)
  have h := abs_le.mp ((P.link i j hp).2.trans
    (exp_le_one_iff.mpr (by nlinarith [exp_pos l])))
  rw [arc, abs_le]
  unfold lag at hi
  unfold spanHalf at *
  push_cast at *
  constructor <;> linarith

end

private def sample (i : Idx P.low) (k : I) (p : FinPlace ℚ) :=
  (arc m μ : ℂ) * lanes.lane k (log p.q + lag P i) * a p

private def targetSum (i : Idx P.low) (k : I) : ℂ :=
  ∑' p : FinPlace ℚ, (log p.q / p.q : ℝ) * a p * lanes.lane k (log p.q + lag P i)

private lemma count (hq : 0 ≤ q) (hm : halo m ν ≤ μ) (i : Idx P.low) (k : I) :
    (∑ j, P.prob i j • sample P lanes i k (P.prime i j)) =
      ((arc m μ * P.factor i : ℝ) : ℂ) * targetSum P lanes i k := by
  let w j p := ({p} : Set _).indicator (fun _ => P.prob i j) (P.prime i j)
  let f j p := (w j p : ℂ) * sample P lanes i k p
  have off j p (ne : p ≠ P.prime i j) : f j p = 0 := by simp [f,w,Ne.symm ne]
  have h j (_ : j ∈ Finset.univ) : Summable (f j) :=
    summable_of_ne_finset_zero (s := {P.prime i j}) fun p hp => off _ _ (by simpa using hp)
  trans ∑' p, ∑ j, f j p
  · rw [Summable.tsum_finsetSum h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_eq_single _ (off j)]
    simp [f,w,Complex.real_smul]
  rw [targetSum, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  simp only [f, sample, ← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases near : |log p.q - T| ≤ μ
  · unfold w
    rw [P.mass i p near]
    unfold weight
    push_cast
    ring
  rw [lanes.compact]
  · simp
  · by_contra! low
    unfold halo spanHalf at hm
    push_cast at hm
    refine near (abs_le.mpr ?_)
    constructor <;> linarith [abs_le.mp low, abs_le.mp (offset P i hq)]

public lemma meanBound (i : Idx P.low) (f g : P.far.I → ℂ) {A : ℝ}
    (h : ∀ j, P.prob i j ≠ 0 → ‖f j - g j‖ ≤ A) :
    ‖(∑ j, P.prob i j • f j) - ∑ j, P.prob i j • g j‖ ≤ A := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, P.prob i j * A := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← smul_sub,norm_smul, norm_of_nonneg (P.graph.prob ..).1]
      by_cases hp : P.prob i j = 0
      · simp [hp]
      exact mul_le_mul_of_nonneg_left (h _ hp) (P.graph.prob ..).1
    _ = A := by rw [← Finset.sum_mul, P.graph.sum, one_mul]

public theorem mix (hμ : 1 ≤ μ) (hq : 0 ≤ q) (hm : halo m ν ≤ μ)
    (i : Idx P.low) {M : ℝ} (ha : ∀ j, P.prob i j ≠ 0 → ‖a (P.prime i j)‖ ≤ M) :
    ∃ ρ : ℂ, ‖ρ‖ = 1 ∧ ∀ k : I,
      ‖(∑ j, P.prob i j • (aim P lanes j k * a (P.prime i j))) -
        (if k = i.1 then ρ else 0)‖ ≤ jitter m μ T q l M := by
  have sl := P.slope_low i.1 i.2
  obtain ⟨ρ,u,peak⟩ := lanes.peak i.1 (lag P i)
    (by rwa [lag, ← neg_add', abs_neg])
  have pos : 0 < arc m μ := arc_pos hμ
  refine ⟨ρ,u,fun k => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (meanBound P i _ (fun j => sample P lanes i k (P.prime i j)) ?_) ?_)
  · intro j hp
    rw [aim,sample, ← sub_mul, ← mul_sub,norm_mul,norm_mul,Complex.norm_of_nonneg pos.le]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (lanes.mesh k _ _ ?_) pos.le)
      (ha _ hp) (norm_nonneg _) (by positivity)
    rw [lag, ← neg_add',abs_neg, ← add_assoc, ← sub_eq_add_neg]
    exact (P.link i j hp).2
  · rw [count P lanes hq hm, if_congr (eq_comm (a:=k)) rfl rfl]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (targetSum P lanes i k) _).trans
      (add_le_add ?_ (peak k))
    rw [← sub_one_mul, norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by unfold farError; positivity)
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,
        ← mul_inv_cancel₀ pos.ne', ← mul_sub,norm_mul,norm_of_nonneg pos.le]
      exact mul_le_mul_of_nonneg_left (P.coeff i) pos.le
    · refine (norm_le_norm_sub_add _ _).trans (add_le_add (peak k) ?_)
      split <;> simp [u]

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
