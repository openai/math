module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon

/-! Dividing by a scalar word with full simple zero divisor. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Ribbon.Law

variable {C : Ac} [Abel C] [Space C] {X : C} [Phases]
variable [Division] [TorsionData] [UnaryLaws] [TorsionLaws] [PhaseLaws]
variable {S : Ribbon X} (h : S.Law)
variable {d : ℤ} {u : P} {f : P → El X}

include h

lemma div_all {I : Type} (t : I → P) (ht : Function.Injective (red ∘ t)) (s : Finset I)
    {v g} (hg : g ∈ code s.card v) (hne : g ≠ 0) (zero : ∀ i ∈ s, g (t i) = 0)
    (hf : f ∈ S.tape d u) (hz : ∀ i ∈ s, f (t i) = 0) :
    ∃ w ∈ S.tape (d-s.card) (u-v), ∀ x, f x = g x • w x := by
  classical
  induction s using Finset.induction_on generalizing d u v f g with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero, sub_zero] at hg ⊢
    by_cases hv : Period v
    · rw [code_zero hv,Submodule.mem_span_singleton] at hg
      obtain ⟨a,rfl⟩ := hg
      have ha : a ≠ 0 := fun e => hne (by rw [e,zero_smul])
      have := h.mul hf (show a⁻¹ • phase (-v) ∈ code 0 (-v) from (code_zero hv.neg).symm ▸
        Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
      rw [add_zero,← sub_eq_add_neg] at this
      exact ⟨_,this, fun x => by rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
        smul_eq_mul,phase_neg_left,← mul_inv, smul_inv_smul₀ (mul_ne_zero ha (phase_ne _ _))]⟩
    · simp [code_zero_of_not hv,hne] at hg
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add,Nat.cast_one] at hg ⊢
    obtain ⟨r,hr,hr'⟩ := (code_div hg (t := fun _ : Unit => t i) (fun _ _ _ => rfl)
      (fun _ => zero i (by simp))).exists
    simp at hr hr'
    have hne' : r ≠ 0 := fun e => hne (funext fun x => by simp [hr',e])
    obtain ⟨w,hw,hw'⟩ := h.div hf (hz i (by simp))
    have dff j (hj : j ∈ s) : thetaFn (t j - t i) ≠ 0 := by
      rw [Ne,TorsionLaws.zero_iff,← red_eq_iff]
      exact fun he => hi (ht he ▸ hj)
    obtain ⟨z,hz',eq⟩ := ih hr hne' (fun j hj =>
      (mul_eq_zero.mp ((hr' _).symm.trans (zero j (by simp [hj])))).resolve_right (dff _ hj)) hw
      (fun j hj => (smul_eq_zero_iff_right (dff _ hj)).mp
        ((hw' _).symm.trans (hz j (by simp [hj]))))
    rw [sub_sub, add_comm (1:ℤ), add_sub_add_right_eq_sub] at hz'
    exact ⟨_,hz',fun x => by rw [hw',hr',eq,mul_comm, mul_smul]⟩



end Ribbon.Law

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
