module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.Amplification
public import OAI.NumberTheory.Langlands.Port.PortObserve
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GoodWirePair
import OAI.NumberTheory.Langlands.Port.PortTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Matching heights (P8 §71.2 and P9 winding)

Via the strengthened equal-width amplification of Epoch,
without renormalizing the input wires to equal rank.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith
open scoped ENNReal

variable [Port.Observe]

section

variable {R : Arith} [R.Ambient] {A B Y : R.Bundle}

omit [Port.Observe] [R.Ambient] in
private lemma height_zero (h : A.rank = 0) (x : A.Cut) : A.height x = 0 := by
  have he : ⊥ = (⊤ : A.Cut) := by
    apply eq_of_le_of_rk_ge bot_le
    rw [Sb.rk_bot, Sb.rk_top]
    exact h.le
  have : x = ⊥ := bot_unique (le_top.trans he.ge)
  simp [this, Bundle.height]

private lemma height_weft_port
    (p : BPort A B) (ha : A.Neutral) (hb : B.Neutral) (hy : Y.Neutral) (hb' : 0 < B.rank)
    {ι : Type} (x : ι → A.Cut) (y : ι → Y.Cut) :
    (B.tensor Y).height (⨆ i, (p.cut (x i)).tensor (y i)) =
      ENNReal.ofReal (B.rank / A.rank) * (A.tensor Y).height (⨆ i, (x i).tensor (y i)) := by
  have rk (X : R.Bundle) : (X.tensor Y).rank = X.rank * Y.rank := R.rank_tensor ..
  obtain h | h := (show 0 ≤ Y.rank from R.rank_nonneg _).eq_or_lt
  · rw [height_zero (by rw [rk, ← h, mul_zero]), height_zero (by rw [rk, ← h, mul_zero]),
        mul_zero]
  simpa only [Port.cut_iSup, Port.cut_tensor, Port.cut_refl, rk,
    mul_div_mul_right _ _ h.ne'] using
    Port.height_cut (A := A.tensor Y) (B := B.tensor Y)
      (p.tensor (.refl Y.inB)) (ha.tensor hy) (hb.tensor hy)
      (by rw [rk]; exact mul_pos hb' h) (⨆ i, (x i).tensor (y i))

end

lemma wireMatch [EpochAmplification] (B : Base) [B.Valid] [B.R.Ambient]
    (hv : ∀ K, (B.artin K).Valid) (hh : ∀ K, (B.artin K).Horizon) :
    WireMatch B := by
  intro K Q Q' w h h'
  obtain ⟨_,hm,hm',hq,hq'⟩ := h.pair h' (hv K) (hh K)
  obtain ⟨A,p,p',ha,hr,he⟩ := EpochAmplification.match_slots hm hm' hq hq'
  have ha' : 0 < A.rank := hr.symm ▸ one_pos
  have aux {t t' : ℝ≥0∞}
      (ht : ENNReal.ofReal (A.rank / Q.bundle.rank) * t =
        ENNReal.ofReal (A.rank / Q'.bundle.rank) * t') :
      t' = ENNReal.ofReal (Q'.bundle.rank / Q.bundle.rank) * t := by
    rw [hr] at ht
    replace ht := congrArg (ENNReal.ofReal Q'.bundle.rank * ·) ht
    simp only [← mul_assoc, ← ENNReal.ofReal_mul hq'.rank_pos.le, ← mul_div_assoc,
      mul_one, div_self hq'.rank_pos.ne', ENNReal.ofReal_one, one_mul] at ht
    exact ht.symm
  constructor
  · intro f
    apply aux
    rw [← Port.height_cut p hq.neutral ha ha',
        ← Port.height_cut p' hq'.neutral ha ha', he]
  · intro Y hy ι f y
    simp only [Sb.rect_eq_tensor]
    apply aux
    rw [← height_weft_port p hq.neutral ha hy ha' (fun i => Q.slot (f i)),
        ← height_weft_port p' hq'.neutral ha hy ha' (fun i => Q'.slot (f i))]
    simp only [he]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
