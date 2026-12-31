module

public import OAI.NumberTheory.Langlands.OC.BudgetApprox

/-!
# Splitting a matrix budget by approximation

If the common error budget (meet) has nonnegative degree, a matrix
with budget a join splits additively.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open Divisor

variable {s : Scale} {F : LField} {m n : Divisor s F} {d e : Raw s F}

lemma Divisor.Rep.of_sup (h : (m ⊔ n).Rep d) :
    ∃ b c, m.Rep b ∧ n.Rep c ∧ b ⊔ c = d := by
  have r := h.sub (m.isRep.sup n.isRep)
  rw [sub_self] at r
  have a := m.isRep.add r
  have b := n.isRep.add r
  rw [add_zero] at a b
  exact ⟨_, _, a, b, by rw [← sup_add]; abel⟩

namespace Mat

variable {X Y : Space s} {M : Mat X Y F}
    {P Q : ∀ v : Place F, Mat X Y v.Comp}

lemma BoxFits.adele (h : BoxFits P d) (r : Valid d) :
    ∀ᶠ i in s.U, ∀ᶠ v in cofinite, ∀ y x, ‖P v i y x‖ ≤ 1 := by
  filter_upwards [h,r.raster] with i hi ri
  have z : ∀ᶠ v in cofinite, d i v = 0 := ri.finite
  filter_upwards [z] with v hv y x
  simpa only [hv, zero_mul, Real.exp_zero] using hi v y x

lemma BoxFits.neg (h : BoxFits P d) : BoxFits (fun v ↦ -P v) d := by
  filter_upwards [h] with i hi v y x
  change ‖-P v i y x‖ ≤ _
  rw [norm_neg]
  exact hi v y x

lemma box_budget (g : X.grade = Y.grade)
    (hp : BoxFits P d) (rp : Rep m d) (hq : BoxFits Q e) (rq : Rep n e)
    (le : n ≤ m) (eq : ∀ v, M.atPlace v = P v + Q v) :
    M.Budget m := by
  have r := rp.sup rq
  rw [sup_of_le_left le] at r
  refine budget_of_arch g r ?_ ?_
  · intro v
    rw [eq]
    exact (hp.atMost rp _).add ((hq.atMost rq _).mono (coeff_mono _ le))
  · filter_upwards [hp,hq] with i p q v y x
    rw [← norm_atPlace, eq]
    have grow {a b : ℝ} (h : a ≤ b) : Real.exp (a * s.K i) ≤ Real.exp (b * s.K i) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((p v y x).trans (grow (le_max_left ..)))
        ((q v y x).trans (grow (le_max_right ..))))

lemma split_box (h : M.Fits (d ⊔ e)) :
    ∃ P : ∀ v : Place F, Mat X Y v.Comp,
      BoxFits P d ∧ BoxFits (fun v ↦ M.atPlace v - P v) e := by
  refine ⟨fun v i ↦ if e i v ≤ d i v then M.atPlace v i else 0, ?_, ?_⟩
  · filter_upwards [h] with i p v y x
    split
    next hv =>
      simpa only [norm_atPlace, Pi.sup_apply, sup_of_le_left hv] using p v y x
    · simp [Real.exp_nonneg]
  · filter_upwards [h] with i p v y x
    simp only [Pi.sub_apply]
    split
    · simp [Real.exp_nonneg]
    next hv =>
      simpa only [sub_zero, norm_atPlace, Pi.sup_apply, sup_of_le_right (le_of_not_ge hv)]
        using p v y x

variable [AdeleBoxBound]

lemma Budget.split (h : M.Budget (m ⊔ n)) (k : 0 ≤ (m ⊓ n).deg) :
    ∃ A B, A + B = M ∧ Mat.Budget A m ∧ Mat.Budget B n := by
  obtain ⟨d,r,hf⟩ := h.witness
  obtain ⟨b,c,rb,rc,rfl⟩ := r.of_sup
  obtain ⟨P,p,q⟩ := split_box hf
  obtain ⟨A,e,s,_,a⟩ := approx P (p.adele rb.valid) (m ⊓ n).isRep k
  refine ⟨A,M-A,add_sub_cancel ..,
    box_budget h.grade p rb a s inf_le_left (by simp),
    box_budget h.grade q rc a.neg s inf_le_right ?_⟩
  intro v
  have eq : (M-A).atPlace v = M.atPlace v - A.atPlace v :=
    Mat.ext fun i y x ↦ map_sub (algebraMap F v.Comp) (M i y x) (A i y x)
  rw [eq]; abel

end Mat
end OAI.NumberTheory.Langlands.OC
