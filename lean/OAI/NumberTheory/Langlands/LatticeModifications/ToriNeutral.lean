module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Blocks
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral

/-! # Neutrality at balanced blocks, and after rotating any steps -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E Leg : Type}

lemma Step.Balanced.rev_perm {m : E → ℕ} {w : List (Step n E)} (h : Balanced m w) :
    (w.map rev).Perm w := by
  classical
  apply List.perm_iff_count.mpr
  intro s
  have e : (w.map rev).count s = w.count s.rev := by
    have hi : Function.Involutive (@Step.rev n E) := rev_rev
    rw [← List.count_map_of_injective w rev hi.injective,rev_rev]
  rw [e]
  by_cases hr : s.rank = 1
  · rw [h.count _ (show s.rev.rank = 1 from hr), h.count _ hr,rev_factor]
  · rw [List.count_eq_zero.mpr (fun he => hr (h.rank s.rev he)),
      List.count_eq_zero.mpr (fun he => hr (h.rank _ he))]

lemma Step.Balanced.neutral {m : E → ℕ} {w : List (Step n E)} (h : Balanced m w)
    (θ : Equiv.Perm E) : Neutral θ w := by
  intro c _
  have e : chargeSum (w.map rev) c = - chargeSum w c := by
    clear h
    induction w <;> simp_all [chargeSum,add_comm]
  rw [chargeSum_perm h.rev_perm] at e
  omega

lemma Arrangement.Blocks.neutral {a : Arrangement n E Leg} {J m} (h : a.Blocks J m)
    (θ : Equiv.Perm E) : Neutral θ (a.order.map a.step) := by
  apply Neutral.perm _ (((a.part_perm J).map a.step).symm)
  rw [List.map_append]
  exact ((h true).neutral θ).append ((h false).neutral θ)

lemma Arrangement.neutral_turned {θ : Equiv.Perm E} {a b : Arrangement n E Leg}
    (ha : Neutral θ (a.order.map a.step))
    (k : Leg → ℤ) (h : ∀ i, b.step i = (a.step i).map (θ ^ k i)) :
    Neutral θ (b.order.map b.step) := by
  have e : a.order.Perm b.order :=
    (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr (by simp [a.mem,b.mem])
  apply Neutral.perm _ (e.map b.step)
  intro c hc
  rw [← ha c hc]
  have hh (e : E) (k : ℤ) : c ((θ^k) e) = c e := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,hc,ih]
    | pred k ih =>
      have e := zpow_add θ 1 (- (k:ℤ) - 1)
      rw [zpow_one,show 1+(-(k:ℤ)-1) = -k by omega] at e
      rw [← hc,← Equiv.Perm.mul_apply,← e,ih]
  simp only [Step.chargeSum,List.map_map,Function.comp_def,h,Step.map_charge,Step.map_factor,hh]

end OAI.NumberTheory.Langlands.LatticeModifications
