module

import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.RankedMoments
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Mesh
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.SignProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Integrate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Realizing the sampling contract at one input
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open MeasureTheory.Langlands
open Surface _root_.MeasureTheory Set

variable {S : Static} {U W : Screen S} {A B : Alphabet}

variable {n : ℕ} [NeZero n] {t : Fin n → ℝ}

private theorem disc_rank (ht : ∀ i, t i ∈ Mesh.stripe i)
    {Y : U.Flag A} (hy : Y.InRange 0 1) :
    |Y.mean - (FinLaw.unif _).expect (fun j => rk (Y.ge (t j)))| ≤
      (n:ℝ)⁻¹ * U.rank := by
  refine (Mesh.discrepancy ht (adds_rank hy)
    (fun _ _ h => rk_mono (Y.ge_antitone h))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Rack.rk_top _ A]
  exact (sub_le_self _ (rk_nonneg _)).trans (rk_mono le_top)

private theorem disc_pair (ht : ∀ i, t i ∈ Mesh.stripe i)
    {Y Z : U.Flag A} (hy : Y.InRange 0 1) (hz : Z.InRange 0 1) :
    |Y.pair Z - (FinLaw.unif _).expect
      (fun j => (Score2.ind (Y.ge (t j))).pair Z)| ≤ (n:ℝ)⁻¹ * U.rank := by
  let f r := (Score2.ind (Y.ge r)).pair Z
  have a : AddsTo unitVol f (Y.pair Z) := by
    rw [Score.pair_comm]
    exact (adds_pair Z hy).congr fun _ => Score.pair_comm ..
  have b (r : ℝ) := adds_pair_ind (Y.ge r) hz
  have m : Antitone f := fun r s h => (b s).mono (b r) fun _ =>
    rk_mono (inf_le_inf (Y.ge_antitone h) le_rfl)
  refine (Mesh.discrepancy ht a m).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Rack.rk_top _ A]
  exact ((b 0).sub (b 1)).mono (adds_const _) fun _ =>
    (sub_le_self _ (rk_nonneg _)).trans (rk_mono le_top)

private theorem represents (ht : ∀ i, t i ∈ Mesh.stripe i)
    {δ M : ℝ} (hn : 2*(n:ℝ)⁻¹ ≤ δ^4) (hm : 0 < M)
    {Y : U.Flag A} (hy : Y.InRange 0 1) :
    Represents (FinLaw.unif _) M δ (sign M Y) (fun i => Y.ge (t i)) := by
  intro W e B f Z hz N hN
  rw [aim, signing.run _ hm, signing.flag _ hm, signing.flag _ hN, signing.pair hm hN]
  have hU := e.left.flag_inRange (U.run_inRange f hy)
  have g := disc_pair ht hU (e.right.flag_inRange hz)
  have i := disc_rank ht hU
  simp only [Beam.ge_flag,Rack.ge_run] at g i
  simp only [Beam.cut_push,Rack.rk_push] at i
  unfold Furnace.hit
  rw [abs_le] at g i ⊢
  have nn : 0 ≤ (n:ℝ)⁻¹ * e.screen.rank :=
    mul_nonneg (by positivity) e.screen.rank_nonneg
  have hn' := mul_le_mul_of_nonneg_right hn e.screen.rank_nonneg
  constructor <;> linarith only [g.1,g.2,i.1,i.2,nn,hn']

public theorem thresholds {δ M r : ℝ} (hn : 2*(n:ℝ)⁻¹ ≤ δ^4) (hm : 0 < M)
    {H : U.Flag A} (h : H.InRange (-M) M) (p : Fee U)
    (hr : p.toll M H ≤ ↑(2*M*r : ℝ)) :
    ∃ (x : Fin n → U.Cut A) (c : Fin n → ℝ),
      (∀ i, ∃ t ∈ Ioc (-M) M, x i = H.ge t) ∧
      (∀ i, p.bill (x i) ≤ c i) ∧ (FinLaw.unif _).expect c ≤ r ∧
      Represents (FinLaw.unif _) M δ H x := by
  obtain ⟨Y, hy, rfl⟩ := (signing.range hm H).mp h
  have hp : 0 < 2*M := by positivity
  rw [Fee.toll, signing.pay p hm Y hy, add_assoc, ← EReal.coe_add, neg_mul,
    neg_add_cancel, EReal.coe_zero, add_zero] at hr
  replace hr := mul_le_mul_of_nonneg_left hr (EReal.coe_nonneg.mpr (inv_nonneg.mpr hp.le))
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hp.ne', EReal.coe_one, one_mul,
    ← EReal.coe_mul, inv_mul_cancel_left₀ hp.ne'] at hr
  obtain ⟨t,c,ht,hc,hl⟩ :=
    Mesh.choose (n := n) (accrues_bill p hy) (fun _ => p.bill_nonneg _) hr
  refine ⟨_, c, fun i => ?_, hc, hl, represents ht hn hm hy⟩
  obtain ⟨lo,hi⟩ := Mesh.sub i (ht i)

  refine ⟨t i*(2*M) + -M, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  change Y.ge (t i) = ((Y.toScore.scale _) + Score.constant (-M)).ge _
  rw [← Score.addConst_eq_add, Score.ge_addConst, add_sub_cancel_right,
    Score.ge_scale _ hp, mul_div_cancel_right₀ _ hp.ne']

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
