module

import OAI.NumberTheory.Langlands.Score.ScoreBounds

public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
import OAI.NumberTheory.Langlands.LovaszConcave
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Adding a costless lining
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections

variable {R : Arith} [R.Coherent] {A : R.Bundle}

open _root_.MeasureTheory OrderDual

omit [R.Coherent] in
theorem neutral_d_top (h : A.Neutral) : A.d ⊤ = 0 :=
  le_antisymm (h.nonpos _) (by simpa [h.deg] using A.deg_le_d_top)

private def inside (h : A.Neutral) : Degree A.Cutᵒᵈ where
  toFun x := A.degree x.ofDual
  bot := neutral_d_top h
  top_ne_bot := by rw [ofDual_top,A.degree.bot]; simp
  bounded := ⟨0,fun x => by rw [EReal.coe_zero]; exact h.nonpos _⟩
  supermod := by
    intro x y
    beta_reduce
    rw [ofDual_sup,ofDual_inf, add_comm (A.degree (x.ofDual ⊓ y.ofDual))]
    exact A.degree.supermod ..
  usc := by
    rw [← metric_eq_ranked]
    exact A.degree.upperSemicontinuous.comp continuous_ofDual

def liningCost (X : Score2 A.Cutᵒᵈ) : ENNReal :=
  ∫⁻ t, (-A.d (X.ge t).ofDual).toENNReal

private theorem identity (h : A.Neutral) (X : Score2 A.Cutᵒᵈ) :
    (inside h).lovasz X.toScore = -↑(liningCost X) := by
  have m : (inside h).Neutral := ⟨fun _ => h.nonpos _, A.degree.bot⟩
  rw [Degree.lovasz,eIntegral_nonpos_eq (Filter.Eventually.of_forall (m.layer_nonpos _))]
  simp_rw [m.layer_eq]
  rfl

variable {X Y : Score2 A.Cutᵒᵈ}

theorem lining_free (h : A.Neutral) (hx : X.Bounded) (hy : Y.Bounded)
    (h0 : ∀ t, -A.d (Y.ge t).ofDual = 0) :
    liningCost (X + Y) ≤ liningCost X := by
  have hz : liningCost Y = 0 := by simp [liningCost,h0]
  have hh : (inside h).lovasz X.toScore + (inside h).lovasz Y.toScore ≤
      (inside h).lovasz (X + Y).toScore :=
    (inside h).lovasz_superadd hx hy
  simpa [-Score2.toScore_add,identity,hz] using hh

theorem lining_cap (h : A.Neutral) {a b c : ℝ} (hab : a ≤ b) (hx : X.InRange a b)
    (hp : ∀ t, -A.d (X.ge t).ofDual ≤ c) :
    liningCost X ≤ ENNReal.ofReal ((b - a) * c) := by
  calc
    _ ≤ ∫⁻ t, (Set.Ioc a b).indicator (fun _ => ENNReal.ofReal c) t := by
      apply lintegral_mono
      intro t
      beta_reduce
      rcases le_or_gt t a with ht | ht
      · rw [hx.ge_eq_top ht, ofDual_top, A.d_bot]
        simp
      rcases le_or_gt t b with hb | hb
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc a b from ⟨ht,hb⟩)]
        exact EReal.toENNReal_le_toENNReal (hp t)
      rw [hx.ge_eq_bot hb, ofDual_bot, neutral_d_top h]
      simp
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc,setLIntegral_const,Real.volume_Ioc,
        ENNReal.ofReal_mul (sub_nonneg.mpr hab),mul_comm]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
