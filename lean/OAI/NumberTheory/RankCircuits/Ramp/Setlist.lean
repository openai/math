/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Ramp.Sum
public import OAI.NumberTheory.RankCircuits.Ramp.Beacon

/-!
Marker order and its running costs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

namespace Tune
variable (x : MVec)

@[internal] def first (k : ℕˢ) : MVec := ★(fun j => if j.val < k then x j else 0)

theorem first_zero : first x 0 = 0 := by standardize; funext; simp
theorem first_all : first x markerCount = x := by standardize; funext; simp

theorem first_step {k : ℕˢ} {j : Marker} (e : hval j = k) :
    first x k j = 0 ∧ first x (k+1) j = x j ∧
    ∀ l, l ≠ j → first x k l = first x (k+1) l := by
  subst k; standardize
  refine ⟨ite_eq_right (by omega), ite_eq_left (by omega), ?_⟩
  intro l ne; beta_reduce; exact if_congr (by omega) rfl rfl

theorem marker_at {k : ℕˢ} (lt : k < markerCount) : ∃ j : Marker, hval j = k := by
  standardize with lt; exact ⟨⟨_,lt⟩,rfl⟩

@[internal] def total (f : ℝˢ ⟶ᵢ ℝˢ) : ℕˢ ⟶ᵢ ℝˢ :=
  ★(fun k => ∑ j, if j.val < k then f (x j) else 0)

theorem total_zero (f : ℝˢ ⟶ᵢ ℝˢ) : total x f 0 = 0 := by
  standardize; simp

theorem total_step (f : ℝˢ ⟶ᵢ ℝˢ) {k : ℕˢ} {j : Marker} (e : hval j = k) :
    total x f (k+1) - total x f k = f (x j) := by
  subst k; standardize
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single j]
  · simp
  · intro i _ n
    split <;> split <;> first | exact sub_self _ | omega
  · simp

theorem profile_total (p : Profile) : total x p.sq markerCount = p.sum x := by
  standardize; simp

@[internal] def fee : ℝˢ ⟶ᵢ ℝˢ := ★[q:=Q 790](fun z => |z|+q⁻¹)

theorem fee_eq (z : ℝˢ) : fee z = |z| + (Q 790)⁻¹ := by standardize; rfl

theorem fee_total : total x fee markerCount =
    (hsum fun j => |x j|) + markerCount * (Q 790)⁻¹ := by
  standardize
  rw [FMeasure.eval_count, show Fintype.ofFinite (Fin _) = Fin.fintype _ from Subsingleton.elim ..]
  simp [Finset.sum_add_distrib]

theorem fee_bounds (k : ℕˢ) : 0 ≤ total x fee k ∧ total x fee k ≤ total x fee markerCount := by
  have p (z : ℝˢ) : 0 ≤ fee z := by rw [fee_eq]; trop
  standardize with p
  refine ⟨Finset.sum_nonneg (fun _ _ => ?_),Finset.sum_le_sum (fun j _ => ?_)⟩
  · split
    · exact p _
    · exact le_rfl
  · rw [ite_eq_left j.isLt]
    split
    · exact le_rfl
    · exact p _

theorem fee_lower : (Q 790)⁻¹ ≤ total x fee markerCount := by
  rw [fee_total]
  suffices 0 ≤ hsum fun j => |x j| by trop
  standardize; rw [FMeasure.eval_count]
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

end Tune

end OAI.NumberTheory.RankCircuits.Ramp
