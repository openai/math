module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.DegreePin
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Join-stable credit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

namespace Credit
variable {R : Arith} [Coherent R]
    {A B : R.Bundle} {t s : ℝ} {x : A.Cut}

lemma of_hn {f : Mor A.gen B.gen} {D : R.Twist} (h : A.Budget B f D) (t : ℝ) :
    Credit B (t - D.deg) (f.push (A.hn.ge t)) := by
  intro y
  have b := (h.net_exchange t (A.hn.ge t) y).trans
    (add_le_add le_rfl (A.degree.net_le_profit t _))
  rw [Degree.net_hn_ge, add_comm _ (B.degree.net _ y)] at b
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp b

lemma lower (h : Credit A s x) (ht : t ≤ s) : Credit A t x := by
  intro y
  rw [A.degree.net_shift t s y, A.degree.net_shift t s (x ⊔ y)]
  exact add_le_add (h y) (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left (rk_mono le_sup_right) (by linarith)))

lemma le (h : Credit A t x) : ((t * rk x : ℝ) : EReal) ≤ A.d x := by
  have q := h ⊥
  rw [Degree.net_bot, sup_bot_eq, Degree.net,
    EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    zero_add] at q
  exact q

open Filter _root_.Topology

lemma iSup {ι : Sort*} (f : ι → A.Cut) (h : ∀ i, Credit A t (f i)) :
    Credit A t (⨆ i, f i) := by
  intro y
  classical
  let g (s : Finset (Set.range f)) : A.Cut := s.sup Subtype.val ⊔ y
  let := Ranked.metricSpace A.Cut
  let : SupConvergenceClass A.Cut := RankMetric.supConvergenceClass _
  have k : Tendsto g atTop (𝓝 (⨆ s, g s)) :=
    tendsto_atTop_iSup (fun _ _ h => sup_le_sup (Finset.sup_mono h) le_rfl)
  have e : (⨆ s, g s) = (⨆ i, f i) ⊔ y := by
    apply le_antisymm
    · refine iSup_le fun s => sup_le_sup (Finset.sup_le ?_) le_rfl
      rintro ⟨_,i,rfl⟩ _
      exact le_iSup f i
    · refine sup_le (iSup_le fun i => le_iSup_of_le {(⟨_, i, rfl⟩ : Set.range f)} ?_)
        (le_iSup_of_le ∅ le_sup_right)
      simp [g]
  rw [← e]
  refine ((A.degree.net_usc t).isClosed_preimage _).mem_of_tendsto k (.of_forall ?_)
  intro s
  change A.degree.net _ y ≤ A.degree.net _ (g s)
  induction s using Finset.induction_on with
  | empty => simp [g]
  | @insert i s _ ih =>
    obtain ⟨_, i, rfl⟩ := i
    simp only [g, Finset.sup_insert, sup_assoc]
    exact ih.trans (h i _)

end Credit
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
