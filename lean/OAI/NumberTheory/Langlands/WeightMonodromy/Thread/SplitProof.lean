module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Split
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Tools
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Seal

/-! # Split tests -/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

variable {K : Type} [Field K] {T : Thermal K} {A B : Row Wires}

private theorem zero_eq : T.test (.zero A) = 0 := by
  classical
  ext i t
  · rw [Thermal.Raw.dn_zero]
    change (Patch.zero (A.Raw i.n)).dn K = _
    simp [Patch.dn, Patch.zero, label, Pi.zero_def]
  · rw [Thermal.Raw.up_zero]
    change (Patch.zero (A.Raw i.n)).up K = _
    simp [Patch.up, Patch.zero, label, Pi.zero_def]
    exact Sheet.reindex (.refl _) (fun _ _ _ => .rfl) (fun _ => (neg_zero).symm) (fun _ => rfl)

private theorem shift_eq (x : LMS.Test A) (c : ℝ) :
    T.test (x.shift c) = (T.test x).shift c := by
  ext i t
  · simp only [Thermal.test, patch, Patch.dn, Patch.shift, Thermal.Raw.shift, Sheet.shift_mk]
    rfl
  · simp only [Thermal.test, patch, Patch.up, Patch.shift, Thermal.Raw.shift, Sheet.shift_mk]
    exact Sheet.reindex (.refl _) (fun _ _ _ => .rfl) (fun _ => (neg_add ..).symm) (fun _ => rfl)

private theorem act_eq (e : A.Iso B) (x : LMS.Test A) :
    T.test (x.act e) = (T.test x).act e := by
  ext i t
  · simp only [Thermal.test, patch, Patch.dn, Patch.act, Thermal.Raw.act, Sheet.map_mk]
    congr 1
    funext a k
    simp [Matrix.mulVec, dotProduct, Mor.wireOver]
    rfl
  · simp only [Thermal.test, patch, Patch.up, Patch.act, Thermal.Raw.act, Sheet.map_mk]
    congr 1
    funext a k
    simp [Matrix.mulVec, dotProduct, Mor.wireOver]
    rfl

private lemma on_zero {I α : Type} [Countable α] {wt : α → ℝ} {f : α → I} :
    (Sheet.mk (.single (0 : Space) wt) f).support ⊆ ({0} : Finset Space) :=
  Sheet.mk_on' (Format.on_single (Finset.mem_singleton_self _))

private theorem patch_dn {I J : Type} (x : Patch I) (y : Patch J) :
    (x.sum y).dn K = forkSum {0} (x.dn K) (y.dn K) := by
  unfold Patch.dn forkSum
  rw [Sheet.map_mk, Sheet.map_mk, Sheet.fork_mk (Finset.singleton_nonempty _) on_zero on_zero]
  unfold Patch.sum
  refine Sheet.reindex (.refl _) ?_ ?_ ?_
  · rintro _ (_|_) (_|_) <;> simp
  · rintro (_|_) <;> rfl
  · rintro (_|_) <;> funext k <;> cases k <;> simp

private theorem patch_up {I J : Type} (x : Patch I) (y : Patch J) :
    (x.sum y).up K = forkSum {0} (x.up K) (y.up K) := by
  unfold Patch.up forkSum
  rw [Sheet.map_mk, Sheet.map_mk, Sheet.fork_mk (Finset.singleton_nonempty _) on_zero on_zero]
  unfold Patch.sum
  refine Sheet.reindex (.refl _) ?_ ?_ ?_
  · rintro _ (_|_) (_|_) <;> simp
  · rintro (_|_) <;> rfl
  · rintro (_|_) <;> funext k <;> cases k <;> simp

open Thermal Filter

public theorem Model.pt_eq_of_wi [ThreadAPI] (M : Model T)
    {x y : T.Raw A} (hx : x.Good) (hy : y.Good)
    (w : ∀ a : T.Scenario, a.Wi x (.refl _) y) : M.pt x = M.pt y := by
  refine M.eq_of_prices hx hy fun J hJ => ?_
  rw [partner_uniform (fun a => Scenario.tends_q a x y J), EReal.coe_zero]
  intro a
  rw [Scenario.q_zero,(w a).replace_left]
  exact (hy.sane a).self hJ

private theorem supported (x : LMS.Test A) : (T.test x).Supported :=
  .of_forall fun i _ => ⟨Sheet.support_single i.zero_mem, Sheet.support_single i.zero_mem⟩

variable [SheetAPI] [ClearAPI]

private theorem sum_wi (x : LMS.Test A) (y : LMS.Test B) (h : A.Same B) (a : T.Scenario) :
    a.Wi ((T.test x).sum h (T.test y)) (.refl _) (T.test (.sum h x y)) := by
  apply a.wi_retag (ClearAPI.clear a)
  apply Eventually.of_forall
  intro i
  simp only [Scenario.dn, Scenario.up, Thermal.test, patch]
  have hsub := Finset.singleton_subset_iff.mpr i.zero_mem
  exact ⟨⟨{0}, Finset.singleton_nonempty _, hsub,on_zero,on_zero,patch_dn _ _⟩,
    ⟨{0}, Finset.singleton_nonempty _, hsub,on_zero,on_zero,patch_up _ _⟩⟩

variable [ThreadAPI]

private theorem good (x : LMS.Test A) : (T.test x).Good := by
  induction x with
  | zero => rw [zero_eq]; exact Raw.good_zero
  | shift x c h => rw [shift_eq]; exact h.shift c
  | act e x h => rw [act_eq]; exact h.act e
  | sum h x y i j =>
    exact Ops.good_wi (i.sum j h) (supported _) _ (sum_wi x y h)

private theorem eval (M : Model T) (x : LMS.Test A) :
    M.pt (T.test x) = x.eval M.sys := by
  induction x with
  | zero => rw [zero_eq,M.pt_zero,LMS.Test.eval]
  | shift x c h => rw [shift_eq,M.pt_shift (good x),h,LMS.Test.eval]
  | act e x h => rw [act_eq,M.pt_act (good x),h,LMS.Test.eval]
  | sum h x y i j =>
    rw [← M.pt_eq_of_wi ((good x).sum (good y) h) (good _) (sum_wi x y h),
      M.pt_sum (good x) (good y),i,j,LMS.Test.eval]

public theorem splitAPI_of_thread : SplitAPI where
  good_test _ _ m := good m
  pt_test M _ m := eval M m

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
