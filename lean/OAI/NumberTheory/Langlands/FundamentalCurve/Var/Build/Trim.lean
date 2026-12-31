module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mask

/-!
# Trim right endpoints of mask jobs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape

namespace Trim

def stop (δ a b : ℝ) := max a (b - δ/2)

lemma stop_le {δ a b : ℝ} (d : 0 ≤ δ) (h : a ≤ b) : stop δ a b ≤ b :=
  max_le h (by linarith)

variable {B : R.Bundle} {δ w : ℝ} (d : 0 ≤ δ)

def job (δ : ℝ) (p : MaskJob B) : MaskJob B := {p with hi := stop δ p.lo p.hi}

include d

lemma valid {J : List (MaskJob B)} (h : MaskJob.ValidList J w) :
    MaskJob.ValidList (J.map (job δ)) w := by
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨l,g,u,c⟩ := h.1 q hq
    exact ⟨l, le_max_left .., (stop_le d g).trans u, c⟩
  · apply List.pairwise_map.mpr
    exact h.2.imp_of_mem fun hp hq hpq ↦ hpq.mono
      (Set.Ioc_subset_Ioc_right (stop_le d (h.1 _ hp).2.1))
      (Set.Ioc_subset_Ioc_right (stop_le d (h.1 _ hq).2.1))

open MaskJob
variable [Arith.Compatible R]

private lemma charge (J : List (MaskJob B)) (Y : B.Cut) :
    |(fees (J.map (job δ))).charge Y - (fees J).charge Y| ≤ δ/2 * J.length * B.rank := by
  induction J with
  | nil => simp
  | cons p J ih =>
    simp only [fees, List.map_cons, job, CutTilt.charge_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    rw [add_sub_add_comm, ← sub_mul, add_comm _ 1, mul_add, mul_one, add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_of_nonneg (gap_nonneg ..)]
    apply mul_le_mul _ _ (gap_nonneg ..) (by linarith)
    · rw [Real.coe_toNNReal', Real.coe_toNNReal', stop]
      grind
    · exact (sub_le_self _ (rk_nonneg (Y ⊓ p.target))).trans ((rk_mono le_top).trans (Sb.rk_top _).le)

omit d in
private lemma bound {J K : List (MaskJob B)} (X : B.Cut) {C : ℝ}
    (h : ∀ Y, (fees K).charge Y - (fees J).charge Y ≤ C) :
    pressure J X w - pressure K X w ≤ C := by
  rw [sub_le_iff_le_add']
  unfold pressure
  apply Degree.capacity_le
  intro Y l
  rw [EReal.coe_add]
  refine le_trans ?_ (add_le_add ((B.degree + (fees K).charges).reward_le_capacity w l) le_rfl)
  rw [Degree.reward, Degree.reward, Degree.add_apply, Degree.add_apply, CutTilt.charges_apply,
    CutTilt.charges_apply, add_right_comm _ _ (C : EReal), add_assoc _ _ (C : EReal),
    ← EReal.coe_add]
  exact add_le_add (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith only [h Y]))) le_rfl

lemma estimate (J : List (MaskJob B)) (X : B.Cut) :
    |pressure (J.map (job δ)) X w - pressure J X w| ≤ δ/2 * J.length * B.rank :=
  abs_sub_le_iff.mpr
    ⟨bound X (fun Y ↦ (abs_sub_le_iff.mp (charge d J Y)).2),
     bound X (fun Y ↦ (abs_sub_le_iff.mp (charge d J Y)).1)⟩

end Trim
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
