module

public import OAI.NumberTheory.Langlands.TiltQuoteTensor
import OAI.NumberTheory.Langlands.PairD1
import OAI.NumberTheory.Langlands.BinStep
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passive factor semicontinuity via tilt quotes

Instead of reducing to a neutral ambient interval, treat any degree
directly. For bounded scores. Each tilt quote applies even after
a passive factor. The formula for its value still uses pairing against
fixed L¹ data (mapped over), therefore enjoys uniform continuity
on the bounded score interval.
-/

public section

namespace OAI.NumberTheory.Langlands

open Degree MeasureTheory Filter _root_.Topology

universe u

variable {L N : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice N] [Ranked N] [CutOK N]
  {F X Y : Score L} {M : ℝ}

private lemma Score.exists_approx_d1 (h : X.L1) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : Score L, Y.Bounded ∧ Y.d1 X ≤ ε := by
  have t : Tendsto (fun n => (X.binStep n).d1 X) atTop (𝓝 0) := by
    simp_rw [binStep, (X.realizes.map _ _).d1 X.realizes, X.law_grid]
    rw [← show (∫ _, (0 : ℝ) ∂X.law) = 0 by simp]
    apply tendsto_integral_of_dominated_convergence (fun x => |x| + 1)
    · exact fun n =>
        (((monotone_roundDown n).measurable.sub measurable_id').norm).aestronglyMeasurable
    · exact (Integrable.norm h).add (integrable_const _)
    · exact fun n => .of_forall fun x => by simpa using sub_roundDown n x
    · exact .of_forall fun x => by simpa using ((tendsto_roundDown x).sub_const x).abs
  obtain ⟨n,hn⟩ := (t.eventually (ge_mem_nhds he)).exists
  exact ⟨_, (X.finiteStep_binStep n).bounded, hn⟩

private lemma pair_map_bound (hM : 0 ≤ M)
    (hx : X.L1) {C : ℝ} (hc : 0 ≤ C) (hy : Y.InRange (-C) C)
    (p : RankHom L N) {Z W : Score N}
    (hz : Z.InRange (-M) M) (hw : W.InRange (-M) M) :
    |(p.mapScore X).pair Z - (p.mapScore X).pair W| ≤
      p.scale * (2 * M * Y.d1 X) + C * Z.d1 W := by
  have i := Score.abs_pair_sub_le_d1 (hy.l2.l1.mapScore p) (hx.mapScore p) hM hz
  have j := Score.abs_pair_sub_le_d1 (hy.l2.l1.mapScore p) (hx.mapScore p) hM hw
  have k := Score.abs_pair_sub_le_d1 hz.l2.l1 hw.l2.l1 hc (hy.mapScore p)
  rw [p.d1_mapScore, abs_le] at i j
  rw [Score.pair_comm Z, Score.pair_comm W, abs_le] at k
  rw [abs_le]
  constructor <;> linarith only [i,j,k]

lemma Score.pair_bound_mapped (hx : X.L1) (hM : 0 ≤ M) {ε : ℝ} (he : 0 < ε) :
    ∃ C, 0 ≤ C ∧
      ∀ {S : Type u} [CompleteLattice S] [Ranked S] [CutOK S]
        (p : RankHom L S) {Z W : Score S}, Z.InRange (-M) M → W.InRange (-M) M →
        |(p.mapScore X).pair Z - (p.mapScore X).pair W| ≤
          p.scale * ε + C * Z.d1 W := by
  have hp : 0 < 2 * M + 1 := by positivity
  obtain ⟨Y,hy,h⟩ := exists_approx_d1 hx (div_pos he hp)
  obtain ⟨C,hc,hy⟩ := hy.exists_inRange
  refine ⟨C,hc,?_⟩
  intro S _ _ _ p Z W hz hw
  refine (pair_map_bound hM hx hc hy p hz hw).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ p.scale_nonneg) le_rfl)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num))
      (div_pos he hp).le).trans_eq (mul_div_cancel₀ _ hp.ne'))

lemma Degree.exists_finite_tiltQuote_lt (D : Degree L)
    (hf : F.Bounded) {s : ℝ} (h : D.lovasz F < ↑s) :
    ∃ X : Score L, X.FiniteStep ∧ D.tiltQuote F X < s := by
  obtain ⟨X,hX,e⟩ := Score.exists_finite_tilts hf.l2
  obtain ⟨t,ht⟩ := ((D.tendsto_tiltQuote₂ hf (fun t => (hX t).bounded.l2) e).eventually
    (gt_mem_nhds h)).exists
  exact ⟨_,hX t,EReal.coe_lt_coe_iff.mp ht⟩

lemma Degree.lovasz_passive_bound (D : Degree L)
    (hM : 0 ≤ M) (hf : F.InRange (-M) M)
    {s : ℝ} (h : D.lovasz F < ↑s) :
    ∃ C, 0 ≤ C ∧
      ∀ {S : Type u} [CompleteLattice S] [Ranked S] [CutOK S]
        (p : RankHom L S) (E : Degree S),
        (∀ X : Score L, X.FiniteStep →
          (E + (p.mapScore X).degree).hn = p.mapScore (D + X.degree).hn) →
        ∀ {Z : Score S}, Z.InRange (-M) M →
          E.lovasz Z ≤ ↑(p.scale * s + C * Z.d1 (p.mapScore F)) := by
  obtain ⟨X,hX,hx⟩ := D.exists_finite_tiltQuote_lt hf.bounded h
  have he := half_pos (sub_pos.mpr hx)
  have hl := hX.bounded.l2.l1
  obtain ⟨C,hc,c⟩ := Score.pair_bound_mapped.{u} hl hM he
  obtain ⟨C',hc',c'⟩ := Score.pair_bound_mapped.{u} (D + X.degree).hn_l1 hM he
  refine ⟨C + C',add_nonneg hc hc',?_⟩
  intro S _ _ _ p E hp Z hz
  have j := (abs_le.mp (c p hz (hf.mapScore p))).1
  have k := (abs_le.mp (c' p hz (hf.mapScore p))).2
  rw [p.pair_mapScore] at j k
  refine (E.lovasz_le_tiltQuote hz.bounded (hl.mapScore p)).trans (EReal.coe_le_coe ?_)
  unfold tiltQuote at j k ⊢
  rw [hp X hX]
  linarith only [j,k]

end OAI.NumberTheory.Langlands
