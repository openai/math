module
import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.RankCircuits.EC.Atlas
public import OAI.NumberTheory.RankCircuits.Igneous.Numbers

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

variable (E : EC.Env)

/-- Canonical coefficient job. -/
def job : Hy (EC.Job E) :=
  ★[j := JN](⟨max E.C (j ^ 8), le_max_left ..⟩)

/-- Exponent in master grid size. -/
@[internal] def depthN : ℕˢ := ★[u := job E](u.k)

/-- Master grid size. -/
@[internal] def masterN : ℕˢ := ★[u := job E](u.d)

@[internal] def primeBase : ℝˢ := std (E.ℓ : ℝ)

@[internal] def master : ℝˢ := masterN E

@[scoped trop_trigger NSA.hnatCast] theorem master_cast :
    (masterN E : ℝˢ) = master E := rfl

theorem depthN_eq : depthN E = JN ^ 8 := by
  have h : ((std E.C : ℕˢ) : ℝˢ) ≤ J ^ 8 := by
    have : ((std E.C : ℕˢ) : ℝˢ) = std (E.C : ℝ) := by standardize; rfl
    rw [this]
    trop
  rw [← JN_cast] at h
  unfold depthN job
  standardize with h
  exact max_eq_right (by exact_mod_cast h)

@[scoped trop_trigger NSA.hnatCast] theorem depthN_cast :
    (depthN E : ℝˢ) = J ^ 8 := by
  rw [depthN_eq, ← JN_cast]
  standardize; norm_cast

theorem masterN_pos : 0 < masterN E := by
  standardize
  exact EC.Job.d_pos _

theorem master_pos : 0 < master E := by
  standardize
  exact Nat.cast_pos.mpr (EC.Job.d_pos _)

/-- log ℓ. -/
@[internal] def primeLog : ℝˢ := hlog (primeBase E)

@[scoped trop_trigger primeBase] theorem primeBase_size :
    11 ≤ primeBase E ∧ primeBase E ≼ 1 := by
  constructor
  · standardize; exact_mod_cast E.ell_large
  · unfold primeBase; trop

@[scoped trop_trigger primeLog] theorem primeLog_size :
    1 ≤ primeLog E ∧ primeLog E ≼ 1 := by
  constructor
  · standardize
    rw [← Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans
      (le_trans (by norm_num : _ ≤ (11:ℝ)) (by exact_mod_cast E.ell_large)))
  · have e : primeLog E = std (Real.log E.ℓ) := by standardize; rfl
    rw [e]; trop

@[scoped trop_trigger hlog] theorem log_master :
    hlog (master E) = J ^ 8 * primeLog E := by
  rw [← depthN_cast E]
  standardize
  simp [EC.Job.d, Real.log_pow]

@[scoped trop_trigger master] theorem master_size :
    0 < master E ∧ 1 ≺ₐ[expJ 6] master E ∧ 1 ≺ₐ[master E] expJ 8 := by
  refine ⟨master_pos E, log_gap_lt (by trop) (master_pos E) ?_ ?_ ?_,
    log_gap_lt (master_pos E) (by trop) ?_ ?_ ?_⟩ <;>
    simp only [log_master, log_expJ, Nat.reduceAdd] <;> trop

example : pencilWidth < master E := by trop
example : (master E)^4 < expJ 8 := by trop
end OAI.NumberTheory.RankCircuits.Igneous
