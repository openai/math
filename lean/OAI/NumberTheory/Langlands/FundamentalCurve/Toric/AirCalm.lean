module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chorus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSTrim
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Lever
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.ThresholdSum

/-!
# Trimming after thresholding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

namespace BS
omit [NeutralTensor R]

lemma mean_threshold (F : BS W) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ((ind (F.s.ge t)).scale a).mean = a * F.sur t := by
  rw [mean_scale _ ha]
  unfold mean Score.nmean sur nrk
  rw [ind_s, Score.mean_ind]

lemma threshold_clip (F : BS W) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ((ind (F.s.ge t)).scale a).d₁ ((F.addConst (-t)).clip 0 a) ≤
      a * (F.sur t - F.sur (t+a)) := by
  let L := (ind (F.s.ge (t+a))).scale a
  let H := (ind (F.s.ge t)).scale a
  let M := (F.addConst (-t)).clip 0 a
  have sandwich (u) : (L.s.ge u ≤ M.s.ge u) ∧ (M.s.ge u ≤ H.s.ge u) := by
    simp only [L,M,H,scale_s,ind_s,Score.ge_scale_ind_nonneg _ ha, clip, sup_s, inf_s,
      addConst_s, cash_s, Score.ge_sup, Score.ge_inf, Score.ge_addConst, Score.ge_constant]
    split_ifs <;> simp
    constructor <;> apply F.s.ge_antitone <;> linarith
  have h : L ≤ M := fun u => (sandwich u).1
  have k : M ≤ H := fun u => (sandwich u).2
  rw [d₁_comm,d₁_of_le k,mul_sub,← mean_threshold _ _ ha, ← mean_threshold _ _ ha]
  exact sub_le_sub_left (rk_mono h) _
end BS

lemma Dial.Air.calm {d : Dial T G U W} {F : BS W} {i : Ink T} [i.Good]
    {u : ℝ} (h : d.Air F i (1/u^10)) (hu : 10 ≤ u) (t : ℝ)
    (thin : 4*u^3 * (F.sur t - F.sur (t+1/u^4)) ≤ 1) :
    d.Calm (F.s.ge t) i u := by
  intro B C _ _ _ _ Y q f hf g l Q H herr
  have up : 0 < u := by linarith
  let M := (F.addConst (-t)).clip 0 (1/u^4)
  let e := d.lever q (g ∘ f)
  refine ((Q ⊗ₛ H).movement_le (Q ⊗ₛ M) e).trans ?_
  have err : (Q ⊗ₛ M).d₁ ((Q ⊗ₛ M).mv e) ≤ _ :=
    (F.trim Q e (d.scan_fixed ..) ..).trans (h q hf g l)
  have clip : H.d₁ M ≤ 1 / u^7 / 4 := by
    refine (F.threshold_clip t (by positivity)).trans ?_
    field_simp at thin ⊢
    linarith
  rw [d₁_tensor]
  grw [err, clip, herr]
  field_simp
  have : 10^3 ≤ u^3 := by gcongr
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
