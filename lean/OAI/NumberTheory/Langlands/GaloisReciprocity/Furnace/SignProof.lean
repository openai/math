module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Signing
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.PairD1
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Centering calculus
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
open _root_.MeasureTheory

-- As Ranked.Balance.pair_shift
private theorem shifted {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F G : Score L} (hf : F.L2) (hg : G.L2) (s t : ℝ) :
    (F.addConst s).pair (G.addConst t) =
      F.pair G + t*F.mean + s*G.mean + rk (⊤ : L) * (s*t) := by
  have a := F.realizes_fst G
  have b := F.realizes_snd G
  have ha := (a.integrable hf.l1).const_mul t
  have hb := (b.integrable hg.l1).const_mul s
  have hab := a.integrable_mul b hf hg
  have c : (∫ _ : ℝ × ℝ, s*t ∂(F.pairGrid G).law) = rk (⊤ : L) * (s*t) := by simp
  erw [(a.addConst s).pair (b.addConst t), a.pair b, a.mean, b.mean, ← c,
    ← integral_const_mul, ← integral_const_mul, ← integral_add hab ha,
    ← integral_add (hab.add ha) hb, ← integral_add ((hab.add ha).add hb) (integrable_const _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply]
  ring

variable {S : Static} {W : Screen S} {A B : Alphabet}

private theorem pair_lip (U V : W.Flag A) {Z : Score (W.Cut A)}
    (hz : Z.InRange (-1) 1) : |U.pair Z - V.pair Z| ≤ U.d1 V := by
  simpa only [one_mul] using Score.abs_pair_sub_le_d1 U.l2.l1 V.l2.l1 zero_le_one hz

private theorem d1_le (U V : W.Flag A) (h : W.rank = 1) : U.d1 V ≤ dist U V := by
  rw [Score2.dist_eq]
  refine (Score.d1_le_sqrt_mul_d2 U.l2 V.l2).trans ?_
  rw [Rack.rk_top, h, Real.sqrt_one, one_mul]

private theorem sign_eq (N : ℝ) (U : W.Flag A) :
    sign N U = (U.scale (2*N)).addConst (-N) :=
  Score2.toScore_injective (Score.addConst_eq_add ..).symm

private theorem sign_range {N : ℝ} (hn : 0 < N) (U : W.Flag A) :
    U.InRange (-N) N ↔ ∃ Z : W.Flag A, Z.InRange 0 1 ∧ U = sign N Z := by
  have hp : 0 < 2*N := by positivity
  constructor
  · intro hu
    refine ⟨(U.addConst N).scale (2*N)⁻¹, ?_, ?_⟩
    · simpa [-mul_inv_rev, ← two_mul, hp.ne'] using ((hu.addConst N).scale (inv_nonneg.mpr hp.le))
    rw [sign_eq]
    apply Score2.toScore_injective
    simp [-mul_inv_rev, Score.scale_scale _ (inv_nonneg.mpr hp.le) hp.le, hp.ne',
      Score.addConst_addConst]
  · rintro ⟨Z,h,rfl⟩
    rw [sign_eq]
    exact ((h.scale hp.le).addConst _).mono (by simp) (by linarith)

public theorem signing : Signing where
  lip := by
    intro S W h A B f U V Z hz
    refine (le_abs_self _).trans ((pair_lip _ _ (hz.mono (by norm_num) le_rfl)).trans ?_)
    rw [Rack.d1_run]
    exact d1_le U V h
  mean_lip h _ U V := by
    simpa [Score.pair_constant] using!
      (pair_lip U V (Z := Score.constant 1) ⟨Score.constant_mono (by norm_num),le_rfl⟩).trans
        (d1_le U V h)
  run _ _ _ := by simp [sign_eq]
  mean_run := Rack.mean_run _
  flag _ _ _ := by simp [sign_eq]
  pair {S W A M N} hm hn U Z := by
    have a : 0 ≤ 2*M := by positivity
    have b : 0 ≤ 2*N := by positivity
    simp only [sign_eq,Score2.toScore_addConst,Score2.toScore_scale]
    rw [shifted (U.l2.scale _) (Z.l2.scale _), Score.mean_scale _ a, Score.mean_scale _ b,
      Score.scale_pair _ _ a, Score.pair_scale _ _ b, Rack.rk_top,
      div_eq_iff (by positivity)]
    ring
  pay {S W A} fee {N} hn Z hz := by
    have a : 0 ≤ 2*N := by positivity
    rw [sign_eq, fee.pay_addConst ⟨_,_,hz.scale a⟩, fee.pay_scale _ a]
  range := sign_range

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
