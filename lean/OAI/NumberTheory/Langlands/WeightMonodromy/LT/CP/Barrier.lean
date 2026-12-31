module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Caps
public import OAI.NumberTheory.Langlands.TraceSample
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# A linear growth barrier

The barrier is `C * profile t`; strongly below half at the middle point
and its neighbors, by a logarithmic gap.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open _root_.Filter Real
open Incidence.Packets

variable {I : Type} {U : UFrame I} {T : I → ℝ}

open Incidence.Packets.Height

variable {w : FinPlace ℚ → ℝ}

@[expose] public section

def profile (t : ℝ) := t - t/log t

def mid (α T : ℝ) := (T + T^α)/2

def Bound (w : FinPlace ℚ → ℝ) (t R C A : ℝ) : Prop :=
  ∃ u : Finset (FinPlace ℚ), mass u ≤ exp (-A*t) ∧
    ∀ p, |log p.q - t| ≤ R → p ∉ u → w p ≤ exp (C * profile t)

/-- Coarse starting envelope. -/
def Envelope (w : FinPlace ℚ → ℝ) (D : ℝ) : Prop :=
  ∀ᶠ t in atTop, ∀ p, log p.q ≤ 2*t → w p ≤ exp (t^D)

end

private theorem gap_eq (t r : ℝ) (ht : log t ≠ 0) (hr : log r ≠ 0) :
    profile t / 2 - profile r =
      (t/2-r)*(1-1/log r) + t*(log t - log r)/(2*log t*log r) := by
  unfold profile; field_simp; ring

variable {t : I → ℝ} (ht : Huge (U.cls t))

include ht

public theorem profile_lower :
    ∀ᶠ i in U.f, t i/2 ≤ profile (t i) := by
  have h : ∀ᶠ i in U.f, t i/log (t i) ≤ t i/2 := by growth [ht]
  filter_upwards [h] with i hi
  unfold profile; linarith

variable {R α : ℝ} (near : ∀ᶠ i in U.f, |T i - t i| ≤ R)
include near

public theorem mid_close (hα : α ≤ 1/2) :
    U.cls (fun i => mid α (T i) - t i/2) ≺ₙ U.cls (fun i => t i / log (t i)^5) := by
  have e : ∀ i, mid α (T i) - t i/2 = ((T i-t i) + (T i)^α)/2 := by
    intro i; unfold mid; ring
  simp_rw [e]
  have sub : ∀ᶠ i in U.f, |(T i)^α| ≤ √(T i) := by
    have h : ∀ᶠ i in U.f, 1 ≤ T i := by growth [ht, near]
    filter_upwards [h] with i hi
    rw [sqrt_eq_rpow, abs_of_nonneg (by positivity)]
    exact rpow_le_rpow_of_exponent_le hi hα
  growth [ht, near, sub]

public theorem mid_range (hα : α ≤ 1/2) :
    ∀ᶠ i in U.f, t i/3 ≤ mid α (T i) ∧ mid α (T i) ≤ 2*t i/3 := by
  have h : ∀ᶠ i in U.f, |mid α (T i) - t i/2| ≤ t i/6 := by
    growth [ht, mid_close ht near hα]
  filter_upwards [h] with i hi
  rw [abs_le] at hi; constructor <;> linarith


private theorem gap_base (hα : α ≤ 1/2) :
    ∀ᶠ i in U.f, profile (mid α (T i)) ≤ half (T i) (edge (T i) (profile (t i))) := by
  let r i := mid α (T i)
  have close := mid_close ht near hα
  have num := mid_range ht near hα
  have lg : ∀ᶠ i in U.f, log (3/2) ≤ log (t i) - log (r i) := by
    have h : ∀ᶠ i in U.f, 0 < t i := by growth [ht]
    filter_upwards [h, num] with i hi hn
    have pos : 0 < r i := (by positivity : 0 < t i/3).trans_le hn.1
    rw [← log_div hi.ne' pos.ne']
    apply log_le_log (by norm_num)
    rw [le_div_iff₀ pos]
    linear_combination (3/2)*hn.2
  let fee i := t i/log (t i)^(5/2:ℝ)
  have debt : ∀ᶠ i in U.f, room (T i) (profile (t i)) ≤ fee i := by
    growth unfold [room, profile] [ht, near]
  have debt' : ∀ᶠ i in U.f, room (T i) (edge (T i) (profile (t i))) ≤ fee i := by
    growth unfold [room, edge, profile] [ht, near]
  have err : ∀ᶠ i in U.f, -(fee i) ≤ (t i/2-r i)*(1-1/log (r i)) := by
    simp_rw [show ∀ i, t i/2-r i = -(r i - t i/2) by exact fun _ => (neg_sub ..).symm]
    growth [close, ht, num]
  have gain : ∀ᶠ i in U.f,
      3*fee i ≤ t i*(log (t i)-log (r i))/(2*log (t i)*log (r i)) := by
    growth [ht, num, lg, log_pos (by norm_num : (1:ℝ)<3/2)]
  have tlog : ∀ᶠ i in U.f, log (t i) ≠ 0 := by growth [ht]
  have rlog : ∀ᶠ i in U.f, log (r i) ≠ 0 := by growth [ht, num]
  filter_upwards [debt,debt',err,gain,tlog,rlog] with i h h' er gn tl rl
  change profile (r i) ≤ _
  rw [half]
  unfold edge at h' ⊢
  linear_combination h + h' + er + gn - gap_eq _ _ tl rl

public theorem gap (hα : α ≤ 1/2) :
    ∀ᶠ i in U.f, ∀ C ≥ 0, ∀ W ≥ C * profile (t i),
      C * profile (mid α (T i)) ≤ half (T i) (edge (T i) W) := by
  have eq (T W : ℝ) : half T (edge T W) = W * (2 * (half T 1)^2) := by
    rw [edge_half, half_eq, half_eq _ W]
    ring
  filter_upwards [gap_base ht near hα] with i h C nn W cost
  rw [eq] at h ⊢
  exact (mul_le_mul_of_nonneg_left h nn).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right cost (by positivity))

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
