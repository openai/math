module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Meter.MeterProduct
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
public import OAI.NumberTheory.Langlands.Degree.PairTensorLaw
public import OAI.NumberTheory.Langlands.Degree.HNMean
public import OAI.NumberTheory.Langlands.RankedMoments

/-! The tensor law from product instruments. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

namespace Meter

open Random Filter
open scoped NNReal

variable {L M N : Type}
variable [CompleteLattice L] [Ranked L] [CutOK L]
variable [CompleteLattice M] [Ranked M] [CutOK M]
variable [CompleteLattice N] [Ranked N] [CutOK N]


variable (P : IndepPair L M N)

lemma book (J : CutTilt L) (K : CutTilt M) :
    ∃ (ι : Type) (_ : Fintype ι) (θ : ι → ℝ≥0) (A : ι → L) (B : ι → M),
      tax θ A = J.charges ∧ tax θ B = K.charges ∧
      tax θ (fun i => P.rect (A i) (B i)) =
        (J.refMap P.left).charges + (K.refMap P.right).charges := by
  have l : Degree.outsideCut (⊤ : L) = 0 := by ext; simp [gap]
  have r : Degree.outsideCut (⊤ : M) = 0 := by ext; simp [gap]
  unfold tax
  induction J with
  | nil =>
    induction K with
    | nil =>
      exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, by simp⟩
    | cons p _ ih =>
      obtain ⟨ι,_,θ,A,B,h₁,h₂,h₃⟩ := ih
      exact ⟨Option ι,inferInstance,(·.elim p.1 θ),(·.elim ⊤ A),(·.elim p.2 B), by
        simp [Fintype.sum_option,l,h₁,h₂,h₃]⟩
  | cons p _ ih =>
    obtain ⟨ι,_,θ,A,B,h₁,h₂,h₃⟩ := ih
    exact ⟨Option ι,inferInstance,(·.elim p.1 θ),(·.elim p.2 A),(·.elim ⊤ B), by
      simp [Fintype.sum_option,r,h₁,h₂,h₃,add_assoc]⟩

omit [CutOK M] in
lemma charges_total (J : CutTilt L) :
    (J.refMap P.left).charges.total = rk (⊤ : M) * J.charges.total := by
  rw [Degree.total, Degree.total, CutTilt.charges_apply, CutTilt.charges_apply,
    EReal.toReal_coe, EReal.toReal_coe]
  induction J with
  | nil => simp
  | cons p _ ih =>
    rw [CutTilt.refMap_cons, CutTilt.charge_cons, CutTilt.charge_cons,
      neg_add,neg_add,ih,mul_add]
    congr 1
    simp [gap, P.rk_top, P.rk_left]
    ring

variable {T H : Type} [AddCommGroup T] [Infinite T] [Random.API]
variable {I : ℕ → Instrument T L H} {J : ℕ → Instrument T M H}
variable {K : ℕ → Instrument T N H} {D : Degree L} {E : Degree M} {C : Degree N}

lemma pair (hi : Probes I D) (hj : Probes J E) (hk : Probes K C)
    (hf : ∀ᶠ n in atTop, Fires (I n) (J n) (K n) P)
    (htor : IsAddTorsion T)
    (hm : C.total = rk (⊤ : M) * D.total + rk (⊤ : L) * E.total) :
    Degree.PairTensorLaw D E C P where
  convCharge X Y := by
    obtain ⟨ι,_,θ,A,B,h₁,h₂,h₃⟩ := book P X Y
    have le := tensor_le hi hj hk hf htor θ A B
    rw [h₁,h₂,h₃,← add_assoc] at le
    have e := Score.eq_of_le_of_mean_ge ?_ (Degree.hn_l1 _) le ?_
    · rw [← e]
      exact P.law_tensor ..
    · exact ((Degree.hn_l1 _).mapScore P.leftHom).add
        ((Degree.hn_l1 _).mapScore P.rightHom)
    · have right : (Y.refMap P.right).charges.total = rk (⊤ : L) * Y.charges.total :=
        charges_total P.swap Y
      rw [P.mean_tensor (Degree.hn_l1 _) (Degree.hn_l1 _)]
      simp only [Degree.mean_hn, Degree.total_add, hm, right, charges_total]
      exact le_of_eq (by ring)




end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
