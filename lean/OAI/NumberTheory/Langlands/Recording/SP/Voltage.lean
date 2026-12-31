module

public import OAI.NumberTheory.Langlands.Recording.SP.Edge
import OAI.NumberTheory.Langlands.Recording.SP.Dot
import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.Recording.ChargeMoments
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps
import OAI.NumberTheory.Langlands.RankHomScore

/-!
# Separating permutation at edge voltage
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP

open Probability.Langlands
open scoped BigOperators
universe u

open Score Finset

variable {I : Type} [Fintype I] [DecidableEq I] {S : Type} [Fintype S] {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C]

/-- Output normalization, width achieved at the edge sign charge scale. -/
def Voltage (C : Ac.{u}) [Abel C] [Measured C] [LengthComplete C]
    (I : Type) [Fintype I] [DecidableEq I] (S : Type) [Fintype S]
    (b : ℕ) (B ε : ℝ) : Prop :=
  ∃ (E : C), 0 < len C E ∧
  ∃ (F : Score (Sb (copies S E))) (p : S → Perm I),
    F.FiniteStep ∧ F.InRange (-1) 1 ∧
    (∀ s, Function.Involutive (p s)) ∧
    EventLoss F p (1 / √(Fintype.card I : ℝ)) ∧ bitCost F p ≤ B / √b ∧
    ε ≤ F.raWidth (edge p univ)

variable {E : C} {F : Score (Sb (copies S E))} {p : S → Perm I}

omit [DecidableEq I] in
private theorem bit_scale (F : Score (Sb (copies S E))) (p : S → Perm I)
    {c : ℝ} (hc : 0 ≤ c) :
    bitCost (F.scale c) p = c * bitCost F p := by
  simp only [bitCost, wireCost,Score.diag,IsoA.score,RankHom.mapScore_scale,nd2]
  rw [d2_scale _ _ hc,mul_div_assoc]

omit [DecidableEq I] [Fintype I] in
private theorem loss_scale {L c : ℝ} (hl : EventLoss F p L) (hc : 0 < c) :
    EventLoss (F.scale c) p (c*L) := by
  intro i j t
  rw [ge_scale _ hc,ge_scale _ hc, add_div, mul_div_cancel_left₀ _ hc.ne']
  exact hl ..

variable {b : ℕ} {B ε : ℝ}

theorem voltage_scale (he : 0 < len C E)
    {L : ℝ} (hl : 1 ≤ L) (hf : F.InRange (-1) 1) (hs : F.FiniteStep)
    (hi : ∀ s, Function.Involutive (p s))
    (hevent : EventLoss F p (L / √(Fintype.card I : ℝ)))
    (hb : bitCost F p ≤ B / √b) (hw : ε ≤ F.raWidth (edge p univ)) :
    Voltage C I S b (L⁻¹ * B) (L⁻¹ * ε) := by
  have hp : 0 < L := by linarith
  have hi0 : 0 < L⁻¹ := by positivity
  have hi1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  refine ⟨E,he,F.scale L⁻¹,p,hs.scale _,(hf.scale hi0.le).mono (by linarith) (by linarith),
    hi,?_,?_,?_⟩
  · simpa only [← mul_div_assoc, inv_mul_cancel₀ hp.ne'] using loss_scale hevent hi0
  · rw [bit_scale _ _ hi0.le, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hb hi0.le
  · apply (mul_le_mul_of_nonneg_left hw hi0.le).trans_eq
    unfold raWidth
    simp_rw [scale_width _ _ hi0.le, ← Finset.mul_expect]

variable [Nonempty I] [Nonempty S] {H : ℝ}

private theorem extract (he : 0 < len C E) (hf : F.L2) (fn : F.nd2 0 ≤ 1)
    (hw : ε ≤ F.raWidth (edge p univ)) (hh : 0 < H) (hk : 3 / H < ε) :
    ∃ m, (∀ i j, |m i j| = 1) ∧ (𝔼 s, (edgeCharge p m s)^2) ≤ H^2 ∧
      1 / H ≤ F.width (edgeCharge p m) := by
  let m (b : I × I → Bool) i j := bipolar (b (i,j))
  let x b := edgeCharge p (m b)
  let w b := F.width (x b)
  let r b := chargeRms (fun _ => E) (x b)
  have rs b : r b ^ 2 = 𝔼 s, (x b s)^2 := by
    rw [show r b = _ from rfl,chargeRms_sq, ← mul_sum, Length.apply_bipro,sum_const,
      card_univ,nsmul_eq_mul]
    rw [expect_eq_sum_div_card]
    rw [mul_comm _ ((len C) E), mul_div_mul_left _ _ he.ne',card_univ]
  have r1 : (𝔼 b, r b ^ 2) = 1 := by
    simp_rw [rs]; rw [expect_comm]
    simp [x,m,edgeCharge_sq]
  have eq b : raCharge (edge p univ) b = x b := by
    funext s
    simp [edge_charge,strand,x,edgeCharge,m,sum_div]
  have wa : ε ≤ 𝔼 b, w b := by simpa only [raWidth,eq] using hw
  obtain ⟨b,hb⟩ : ∃ b, (1 + 2 * r b ^ 2) < H * w b := by
    by_contra! h
    have le := expect_le_expect (s:=univ) (fun b _ => h b)
    rw [← Finset.mul_expect, expect_add_distrib, ← Finset.mul_expect, r1,
      Fintype.expect_const] at le
    rw [div_lt_iff₀ hh] at hk
    nlinarith
  have rn : 0 ≤ r b := chargeRms_nonneg ..
  have wb : w b ≤ 2*r b :=
    (width_le hf (x b)).trans (mul_le_of_le_one_right (by positivity) fn)
  refine ⟨m b, fun i j => abs_bipolar _, (rs b).symm.le.trans ?_, (div_le_iff₀ hh).mpr ?_⟩
  · apply pow_le_pow_left₀ rn
    nlinarith
  · change 1 ≤ w b * H
    nlinarith

theorem Voltage.readPerm (v : Voltage C I S b B ε)
    (hh : 0 < H) (hk : 3 / H < ε) (hb : B ≤ H)
    (hn : ∀ {E : C} (F : Score (Sb (copies S E))), F.InRange (-1) 1 → F.nd2 0 ≤ 1) :
    ReadPerm C I S b H := by
  obtain ⟨E,he,F,p,fs,hf,i,event,bit,w⟩ := v
  obtain ⟨m,hm,r,wm⟩ := extract he hf.l2 (hn F hf) w hh hk
  have h : 0 < √(Fintype.card I : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨E,he,F.scale √(Fintype.card I : ℝ),p,m,fs.scale _,by simpa using hf.scale h.le,
    i,by simpa [h.ne'] using loss_scale event h,?_,hm,r,?_⟩
  · rw [bit_scale _ _ h.le,mul_comm H, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (bit.trans (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _))) h.le
  · rw [scale_width _ _ h.le, ← mul_one_div _ H]
    exact mul_le_mul_of_nonneg_left wm h.le

omit [Nonempty S] [Nonempty I] in
theorem Voltage.dotPerm (v : Voltage C I S b B ε)
    (hb : 0 < b) (hi : Fintype.card I = 2 ^ (8*b+1))
    {δ} (hd : 0 ≤ δ) (T : Transfer.{u} ε δ)
    (hh : 1/H ≤ δ/2) (hk : B ≤ H) :
    DotPerm C I S b H := by
  obtain ⟨E,he,F,p,fs,hf,i,event,bit,w⟩ := v
  exact ⟨E,he,F,p,fs,hf,i,event,
    bit.trans (div_le_div_of_nonneg_right hk (Real.sqrt_nonneg _)),
    fun n hn => hh.trans (dot_width p hb hn hi hd T hf w)⟩

end OAI.NumberTheory.Langlands.Recording.SP
