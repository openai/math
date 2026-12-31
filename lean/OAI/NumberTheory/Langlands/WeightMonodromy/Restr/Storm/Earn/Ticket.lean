module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.Target
import OAI.NumberTheory.Langlands.BandBasic

/-!
Paying for capacity and combining witnesses by join.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
open Thick Packet

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D} {C : Chart A} {L : Panel.Law Ω}

def Ticket (C : Chart A) (ν : Digits) (d T w : ℝ) (J : Band K.G) (b : ℝ) : Prop :=
  ∃ U, -A.ar.d (C.row ν) U +
    ((d * rk U + T * gap (C.mark ν (J.profile w)) U : ℝ) : EReal) ≤ b

variable {ν : Digits} {d T w : ℝ}

theorem admit_mask (hw : 0 ≤ w) (h : w * logPrime r.anchor ≤ D) (J : Band K.G) :
    Admit r D (J.profile w) := by
  have hn : 0 ≤ logPrime r.anchor := Real.log_nonneg (by exact_mod_cast r.anchor.prop.one_lt.le)
  exact fun x g => (mul_le_mul_of_nonneg_right
    ((J.profile_apply_le ..).trans (max_le le_rfl hw)) hn).trans h

namespace Ticket

theorem mono {J : Band K.G} {b b' : ℝ} (h : Ticket C ν d T w J b) (hle : b ≤ b') :
    Ticket C ν d T w J b' := by
  obtain ⟨U, h⟩ := h
  exact ⟨U, h.trans (EReal.coe_le_coe hle)⟩

theorem many (hA : A.Good L) (hC : C.Law) (hν : FitsCut D ν)
    (hd : 0 ≤ d) (hT : 0 ≤ T) (hw : 0 ≤ w) (h : w * logPrime r.anchor ≤ D)
    {ι : Type} {J : ι → Band K.G} {b : ι → ℝ}
    (pay : ∀ i, Ticket C ν d T w (J i) (b i)) (u : Finset ι) :
    Ticket C ν d T w (u.sup J) (∑ i ∈ u, b i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨⊥, ?_⟩
    simp [hC.zero hν]
  | @insert i u hi ih =>
    obtain ⟨U, g⟩ := pay i
    obtain ⟨V, k⟩ := ih
    rw [Finset.sup_insert, Finset.sum_insert hi]
    refine ⟨U ⊔ V, ?_⟩
    rw [EReal.coe_add (b i), Band.profile_sup, hC.join hν (admit_mask hw h _) (admit_mask hw h _)]
    refine le_trans ?_ (add_le_add g k)
    conv_rhs => rw [add_add_add_comm]
    apply add_le_add
    · rw [← sub_eq_add_neg,
        ← EReal.neg_add (Or.inr (A.ar.d_ne_top _ _)) (Or.inl (A.ar.d_ne_top _ _))]
      refine EReal.neg_le_neg_iff.mpr ((A.ar.d_super _ _ _).trans ?_)
      exact add_le_of_nonpos_right ((hA.tower.flat 0).d_nonpos ..)
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      conv_rhs => rw [add_add_add_comm, ← mul_add, ← mul_add]
      apply add_le_add
      · rw [← rk_sup_add_rk_inf]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (rk_nonneg _)) hd
      · exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
          (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)) hT

end Ticket
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
