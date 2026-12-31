module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rebate
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Distance transmission

For thin families of beams, aggregate call and squared-distance
contraction. And reverse inequalities with error controlled by fees and
residual rank.
-/

public section
noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open MeasureTheory.Langlands Probability.Langlands

variable {S : Static} {X : Screen S} {A : Alphabet}
  {ι : Type*} [Fintype ι] {Y : ι → Screen S}
  {b : ∀ i, Beam X (Y i)} {w : ι → ℝ}
  {c : ℝ}

private theorem addsTo_call (F G : X.Flag A) (s : ℝ) :
    AddsTo volume (fun t => gap (F.ge (t+s)) (G.ge t)) (callPayoff (F.diffLaw G) s) :=
  ⟨Score.integrable_gap_ge F.l2.l1 G.l2.l1 _, Score.integral_gap_ge ..⟩

namespace Beam.Thin

theorem call_le (h : Thin b w c) (F G : X.Flag A) (s : ℝ) :
    (∑ i, w i * callPayoff (((b i).flag F).diffLaw ((b i).flag G)) s) ≤
      c * callPayoff (F.diffLaw G) s :=
  (AddsTo.finsetSum _ (fun _ _ => (addsTo_call _ _ s).const_mul _)).mono
    ((addsTo_call F G s).const_mul c) (fun _ => h.gap_le ..)

private theorem addsTo_dist (F G : X.Flag A) :
    AddsTo (volume.restrict (Set.Ioi 0))
      (fun s => 2 * (callPayoff (F.diffLaw G) s + callPayoff (G.diffLaw F) s))
      (dist F G ^ 2) := by
  have hi (U V : X.Flag A) : Integrable (callPayoff (U.diffLaw V))
      (volume.restrict (Set.Ioi 0)) :=
    integrableOn_callPayoff (Score.memLp_diffLaw U.l2 V.l2) _
  rw [Score2.dist_eq, Score.d2_sq_eq_diffLaw,
    integral_sq_eq_callPayoff (Score.memLp_diffLaw F.l2 G.l2), Score.map_neg_diffLaw]
  exact ((AddsTo.of_integrable (hi ..)).add (AddsTo.of_integrable (hi ..))).const_mul 2

theorem dist_sq_le (h : Thin b w c) (F G : X.Flag A) :
    (∑ i, w i * dist ((b i).flag F) ((b i).flag G) ^ 2) ≤ c * dist F G ^ 2 := by
  refine (AddsTo.finsetSum _ (fun i _ => (addsTo_dist _ _).const_mul _)).mono
    ((addsTo_dist F G).const_mul c) ?_
  intro s
  dsimp only
  simp_rw [mul_left_comm _ (2:ℝ), ← Finset.mul_sum]
  rw [mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (h.call_le F G s) (h.call_le G F s)

variable {F G : X.Flag A} {M : ℝ}

theorem abs_dist_sq_loss (h : Thin b w c) (hm : 0 ≤ M)
    (hf : F.InRange (-M) M) (hg : G.InRange (-M) M) :
    |c * dist F G ^ 2 - (∑ i, w i * dist ((b i).flag F) ((b i).flag G) ^ 2) -
      2 * ∑ i, w i * (b i).rebate F G| ≤ 12*M^2 * residual b w c (⊤ : X.Cut A) := by
  have hf' := abs_le.mp (h.pair_sub_rebate hm hm hf hf)
  have hg' := abs_le.mp (h.pair_sub_rebate hm hm hg hg)
  simp only [rebate_self, sub_zero] at hf' hg'
  have hfg := abs_le.mp (h.pair_sub_rebate hm hm hf hg)
  simp only [mul_sub, Finset.sum_sub_distrib] at hfg
  have eq {Z : Screen S} (U V : Z.Flag A) (w : ℝ) :
      w * dist U V ^ 2 = w * U.pair U + w * V.pair V - 2 * (w * U.pair V) := by
    rw [Score2.dist_eq, Score.d2_sq U.l2 V.l2]
    ring
  simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [abs_le]; constructor <;> linarith

end Beam.Thin

namespace Fee.Charges

open Beam

private theorem addsTo_d1 {F G : X.Flag A} {M : ℝ}
    (hf : F.InRange (-M) M) (hg : G.InRange (-M) M) :
    AddsTo (bandVol M) (fun t => rdist (F.ge t) (G.ge t)) (F.d1 G) := by
  have eq : AddsTo volume (fun t => rdist (F.ge t) (G.ge t)) (F.d1 G) :=
    ⟨Score.integrable_rdist_ge F.l2.l1 G.l2.l1, (Score.d1_eq_integral ..).symm⟩
  refine eq.restrict measurableSet_Ioc fun t ht => ?_
  have e : F.ge t = G.ge t := by
    rcases le_or_gt t (-M) with hl|hl
    · have ef : F.ge t = ⊤ := top_unique (by simpa [hl] using hf.1 t)
      have eg : G.ge t = ⊤ := top_unique (by simpa [hl] using hg.1 t)
      rw [ef, eg]
    · have hu : ¬ t ≤ M := fun h => ht ⟨hl,h⟩
      have ef : F.ge t = ⊥ := bot_unique (by simpa [hu] using hf.2 t)
      have eg : G.ge t = ⊥ := bot_unique (by simpa [hu] using hg.2 t)
      rw [ef, eg]
  rw [e, rdist_self]

variable {p : Fee X} (h : p.Charges b w) (hb : Thin b w c)

include h hb

theorem gap_loss (x y : X.Cut A) :
    (↑(c * gap x y - (∑ i, w i * gap ((b i).cut x) ((b i).cut y)) -
      residual b w c (⊤ : X.Cut A) : ℝ) : EReal) ≤ p.bill x + p.bill y := by
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (h.gain_le x y)
  linarith [residual_gap b w c x y, hb.residual_nonneg (x ⊓ y),
    hb.monotone (show x ≤ ⊤ from le_top)]

theorem rdist_loss (x y : X.Cut A) :
    (↑(c * rdist x y - (∑ i, w i * rdist ((b i).cut x) ((b i).cut y)) -
      2 * residual b w c (⊤ : X.Cut A) : ℝ) : EReal) ≤
        (↑(2:ℝ) : EReal) * (p.bill x + p.bill y) := by
  have h₁ := h.gap_loss hb x y
  have h₂ := h.gap_loss hb y x
  rw [add_comm (p.bill y)] at h₂
  have le := add_le_add h₁ h₂
  rw [← EReal.coe_add] at le
  rw [show (↑(2:ℝ) : EReal) = 1+1 by rw [show (2:ℝ)=1+1 by norm_num]; simp,
    EReal.right_distrib_of_nonneg (by norm_num) (by norm_num), one_mul]
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) le
  simp only [rdist, mul_add, Finset.sum_add_distrib]
  exact le_of_eq (by ring)

theorem d1_loss {F G : X.Flag A} {M : ℝ} (hm : 0 ≤ M)
    (hf : F.InRange (-M) M) (hg : G.InRange (-M) M) :
    (↑(c * F.d1 G - (∑ i, w i * ((b i).flag F).d1 ((b i).flag G)) -
      4*M * residual b w c (⊤ : X.Cut A) : ℝ) : EReal) ≤
        (↑(2:ℝ) : EReal) * (p.toll M F + p.toll M G) := by
  let R := residual b w c (⊤ : X.Cut A)
  have flat : AddsTo (bandVol M) (fun _ => 2*R) (4*M*R) := by
    convert AddsTo.const (bandVol M) (2*R) using 1
    rw [bandVol_mass hm]; ring
  have left := ((((addsTo_d1 hf hg).const_mul c).sub (AddsTo.finsetSum Finset.univ
    (fun i _ => (addsTo_d1 ((b i).flag_inRange hf) ((b i).flag_inRange hg)).const_mul
      (w i)))).sub flat).accrues
  exact left.mono (((p.toll_accrues hf).add (p.toll_accrues hg)).mul (by norm_num))
    (fun t => h.rdist_loss hb ..)

theorem dist_sq_loss {F G : X.Flag A} {M : ℝ} (hm : 0 ≤ M)
    (hf : F.InRange (-M) M) (hg : G.InRange (-M) M) :
    (↑(c * dist F G ^ 2 - (∑ i, w i * dist ((b i).flag F) ((b i).flag G) ^ 2) -
      12*M^2 * residual b w c (⊤ : X.Cut A) : ℝ) : EReal) ≤
        ↑(4*M : ℝ) * (p.toll M F + p.toll M G) := by
  have le := h.rebate_le hm hm hf hg
  rw [← EReal.left_distrib_of_nonneg (p.toll_nonneg hf) (p.toll_nonneg hg)] at le
  rw [show 4*M = 2*(2*M) by ring, EReal.coe_mul, mul_assoc (↑(2:ℝ) : EReal)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (EReal.coe_nonneg.mpr (by norm_num)))
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  linarith [(abs_le.mp (hb.abs_dist_sq_loss hm hf hg)).2]

end Fee.Charges
end OAI.NumberTheory.Langlands.GaloisReciprocity
