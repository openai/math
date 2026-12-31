module

public import OAI.CategoryTheory.Langlands.SingularAPI
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.ScoreTensorSlice
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.Probability.Langlands.Call
import OAI.Probability.Langlands.CallConvolution
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import Mathlib.MeasureTheory.Group.Integral

/-!
# Generic singular calculus

PairLaw sees f through intersection ranks of f(F-level) with G-level.
Displacement = score difference on image; hence layer-cake and vanishing.
Tensor via rectangle projection and product grids.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands Probability.Langlands

open _root_.MeasureTheory Set
open scoped Ac

local notation "S(" X ")" => Score (Sb X)

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y Z W : C}
  (F : S(X)) (G : S(Y)) (H : S(Z)) (K : S(W)) (f : Mor X Y)

/-! ## Pair law -/

namespace SingProof

lemma factor_rank (H : S(Z)) {p : Mor X Y} {i : Mor Y Z}
    (hp : p.Epic) (hi : i.Monic) (x y : ℝ) :
    rk ((hp.pushScore F).ge x ⊓ (hi.pullScore H).ge y) =
      rk ((p ≫ₐ i).push (F.ge x) ⊓ H.ge y) := by
  rw [Mor.seq_push, ← Mor.push_inf_pull]
  exact ((len C).sb_push_monic hi _).symm

lemma factor_rank' (x y : ℝ) :
    rk ((f.factor_epic.pushScore F).ge x ⊓ (f.range.incl_monic.pullScore G).ge y) =
      rk (f.push (F.ge x) ⊓ G.ge y) := by
  rw [factor_rank, Mor.factor_incl]

public lemma _root_.OAI.NumberTheory.Langlands.pairSingLaw_real (x y : ℝ) :
    (pairSingLaw F G f).real (Ici x ×ˢ Ici y) =
      rk (f.push (F.ge x) ⊓ G.ge y) := by
  rw [pairSingLaw, Score.pairLaw_real_Ici_prod_Ici, factor_rank']

lemma uniq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ x y, μ.real (Ici x ×ˢ Ici y) = rk (f.push (F.ge x) ⊓ G.ge y)) :
    pairSingLaw F G f = μ :=
  Score.pairLaw_unique _ _ ⟨inferInstance, fun x y => (h x y).trans (factor_rank' ..).symm⟩

lemma factor (H : S(Z)) {p : Mor X Y} {i : Mor Y Z}
    (hp : p.Epic) (hi : i.Monic) :
    pairSingLaw F H (p ≫ₐ i) = (hp.pushScore F).pairLaw (hi.pullScore H) :=
  uniq _ _ _ fun x y => by rw [Score.pairLaw_real_Ici_prod_Ici, factor_rank]

lemma pairAid (T : S(X)) : pairSingLaw F T (aid _) = F.pairLaw T :=
  uniq _ _ _ fun x y => by rw [Score.pairLaw_real_Ici_prod_Ici, Mor.aid_push]

lemma diff : singLaw F G f =
    (f.factor_epic.pushScore F).diffLaw (f.range.incl_monic.pullScore G) := rfl

lemma mass : (singLaw F G f).real univ = (len C).rk f := by
  rw [diff, Score.diffLaw_real_univ, Sb.rk_top]
  rfl

lemma iso (e : IsoA X Z) (d : IsoA Y W) :
    pairSingLaw (e.score F) (d.score G) (e.inv ≫ₐ f ≫ₐ d.hom) = pairSingLaw F G f := by
  refine uniq _ _ _ fun x y => ?_
  rw [pairSingLaw_real, IsoA.ge_score, IsoA.ge_score, Mor.seq_push, Mor.seq_push]
  rw [← e.pull_eq_push]
  change _ = rk (d.sub (f.push (e.sub.symm (e.sub _))) ⊓ d.sub _)
  rw [OrderIso.symm_apply_apply, ← map_inf, IsoA.rk_sub]

end SingProof

/-! ## Transformations through image -/

variable {f}

namespace Mor.Epic

variable (hf : f.Epic)

public lemma pushScore_constant (c : ℝ) :
    hf.pushScore (.constant c) = .constant c := by
  refine Score.ext (funext fun t => ?_)
  rw [ge_pushScore, Score.ge_constant, Score.ge_constant]
  split
  · rw [Mor.push_top, hf.range]
  · exact f.push_bot

public lemma pushScore_scale (a : ℝ) :
    hf.pushScore (F.scale a) = (hf.pushScore F).scale a := by
  rcases lt_or_ge 0 a with ha | ha
  · refine Score.ext (funext fun t => ?_)
    rw [ge_pushScore, Score.ge_scale _ ha, Score.ge_scale _ ha]
    rfl
  · rw [Score.scale_neg_or_zero _ ha, Score.scale_neg_or_zero _ ha]
    exact hf.pushScore_constant 0

public lemma pushScore_l1 {F : S(X)} (h : F.L1) : (hf.pushScore F).L1 := by
  rw [Score.l1_iff_integrable_rdist, Score.zero_def, ← hf.pushScore_constant]
  refine ((F.l1_iff_integrable_rdist).mp h).mono'
    (Score.measurable_rdist_ge ..).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (rdist_nonneg ..)]
  exact f.dist_push_le _ _

end Mor.Epic

namespace Mor.Monic

variable (hf : f.Monic)

public lemma pullScore_constant (c : ℝ) :
    hf.pullScore (.constant c) = .constant c := by
  refine Score.ext (funext fun t => ?_)
  rw [ge_pullScore, Score.ge_constant, Score.ge_constant]
  split
  · exact f.pull_top
  · rw [Mor.pull_bot, hf.ker]

public lemma pullScore_scale (a : ℝ) :
    hf.pullScore (G.scale a) = (hf.pullScore G).scale a := by
  rcases lt_or_ge 0 a with ha | ha
  · refine Score.ext (funext fun t => ?_)
    rw [ge_pullScore, Score.ge_scale _ ha, Score.ge_scale _ ha]
    rfl
  · rw [Score.scale_neg_or_zero _ ha, Score.scale_neg_or_zero _ ha]
    exact hf.pullScore_constant 0

public lemma pullScore_l1 {G : S(Y)} (h : G.L1) : (hf.pullScore G).L1 := by
  rw [Score.l1_iff_integrable_rdist, Score.zero_def, ← hf.pullScore_constant]
  refine ((G.l1_iff_integrable_rdist).mp h).mono'
    (Score.measurable_rdist_ge ..).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (rdist_nonneg ..)]
  exact f.dist_pull_le _ _

end Mor.Monic

namespace SingProof
variable (f)

lemma aidLaw : singLaw F F (aid _) = ENNReal.ofReal (len C X) • Measure.dirac 0 := by
  rw [singLaw, pairAid]
  change F.diffLaw F = _
  rw [F.realizes.diffLaw F.realizes]
  simp_rw [sub_self]
  rw [Measure.map_const, ← ofReal_measureReal (μ := F.grid.law), F.grid.total, Sb.rk_top]

lemma constLaw (a b : ℝ) :
    singLaw (.constant a) (.constant b) f =
      ENNReal.ofReal ((len C).rk f) • Measure.dirac (a-b) := by
  rw [diff, Mor.Epic.pushScore_constant, Mor.Monic.pullScore_constant]
  let D := (Score.constant (L := Sb f.range.obj) a).grid
  rw [(D.realizes_constant a).diffLaw (D.realizes_constant b),
    Measure.map_const, ← ofReal_measureReal (μ := D.law), D.total, Sb.rk_top]
  rfl

lemma scaleLaw {a : ℝ} (ha : 0 ≤ a) :
    singLaw (F.scale a) (G.scale a) f = (singLaw F G f).map (a * ·) := by
  rw [diff, diff, Mor.Epic.pushScore_scale, Mor.Monic.pullScore_scale]
  let A := f.factor_epic.pushScore F
  let B := f.range.incl_monic.pullScore G
  have h := A.realizes_fst B
  have k := A.realizes_snd B
  rw [(h.scale ha).diffLaw (k.scale ha), h.diffLaw k,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_sub]

lemma ceiling (t : ℝ) : singLaw F G f (Ioi t) = 0 ↔ f.ScoreCost F G t := by
  rw [diff]
  let A := f.factor_epic.pushScore F
  let B := f.range.incl_monic.pullScore G
  have h := A.realizes_fst B
  have k := A.realizes_snd B
  trans A ≤ B.addConst t
  · rw [h.diffLaw k, Measure.map_apply (by fun_prop) measurableSet_Ioi,
      h.le_iff (k.addConst t), Filter.EventuallyLE, ae_iff]
    simp [lt_sub_iff_add_lt', Set.preimage]
  · rw [Score.le_def, Mor.ScoreCost]
    refine forall_congr' fun t => ?_
    rw [Score.ge_addConst]
    unfold A B
    rw [Mor.Monic.ge_pullScore, Mor.Epic.ge_pushScore, ← Mor.push_le_iff, ← Mor.seq_push,
      Mor.factor_incl]

/-! ## Calls -/

lemma facet (x y : ℝ) :
    gap ((f.factor_epic.pushScore F).ge x) ((f.range.incl_monic.pullScore G).ge y) =
      gap (f.push (F.ge x)) (G.ge y) := by
  rw [Mor.Monic.ge_pullScore, Mor.Epic.ge_pushScore, ← Mor.gap_gc, ← Mor.seq_push, Mor.factor_incl]

lemma integralGap (t : ℝ) :
    singCall F G f t = ∫ x, gap (f.push (F.ge x)) (G.ge (x-t)) := by
  rw [singCall, diff, ← Score.integral_gap_ge, ← integral_sub_right_eq_self _ t]
  simp only [sub_add_cancel, facet]

variable {F G H} (hF : F.L1) (hG : G.L1)
include hF hG

lemma first (f : Mor X Y) : Integrable id (singLaw F G f) :=
  Score.integrable_diffLaw (f.factor_epic.pushScore_l1 hF) (f.range.incl_monic.pullScore_l1 hG)

lemma intGap (f : Mor X Y) (t : ℝ) :
    Integrable (fun x => gap (f.push (F.ge x)) (G.ge (x-t))) := by
  simpa only [sub_add_cancel, facet] using
    (Score.integrable_gap_ge (f.factor_epic.pushScore_l1 hF) (f.range.incl_monic.pullScore_l1 hG)
      t).comp_sub_right t

lemma addGap (f g : Mor X Y) (t : ℝ) :
    singCall F G (f+g) t ≤ singCall F G f t + singCall F G g t := by
  simp only [integralGap]
  have hf := intGap hF hG f t
  have hg := intGap hF hG g t
  rw [← integral_add hf hg]
  refine integral_mono (intGap hF hG ..) (hf.add hg) fun x => ?_
  simp only [Mor.gap_push_eq_rk, Mor.add_seq, Mor.seq_add]
  exact (len C).rk_add_le ..

lemma seqGap (hH : H.L1) (f : Mor X Y) (g : Mor Y Z) (t u : ℝ) :
    singCall F H (f ≫ₐ g) (t+u) ≤ singCall F G f t + singCall G H g u := by
  rw [integralGap G H, ← integral_sub_right_eq_self _ t, integralGap, integralGap]
  have hf := intGap hF hG f t
  have hg := (intGap hG hH g u).comp_sub_right t
  rw [← integral_add hf hg]
  refine integral_mono (intGap hF hH ..) (hf.add hg) fun x => ?_
  simp only [Mor.seq_push, ← sub_sub]
  exact (gap_triangle _ (g.push (G.ge (x-t))) _).trans (add_le_add (g.gap_push ..) le_rfl)

end SingProof

/-! ## Tensor formulas -/

section

variable [Tensor C] [TensorMeasured C] {g : Mor Z W}

public lemma Mor.Epic.pushScore_tensor (hf : f.Epic) (hg : g.Epic) :
    (hf.tensor hg).pushScore (F.tensor H) = (hf.pushScore F).tensor (hg.pushScore H) := by
  refine Score.ext_gt fun t => ?_
  simp only [gt_pushScore, Score.tensor, IndepPair.gt_tensor_rat, Sb.pair_rect]
  rw [(Mor.gc (f ⊗ₐ g)).l_iSup]
  exact iSup_congr (fun q => Sb.push_tensor ..)

public lemma Mor.Monic.pullScore_tensor (hf : f.Monic) (hg : g.Monic) :
    (hf.tensor hg).pullScore (G.tensor K) = (hf.pullScore G).tensor (hg.pullScore K) := by
  refine Score.ext_gt fun t => (hf.tensor hg).push_injective ?_
  rw [gt_pullScore, Mor.push_pull, Mor.range_tensor, ← Sb.pair_rect,
    Score.tensor, IndepPair.inf_rect_gt_tensor, Score.tensor, IndepPair.gt_tensor_rat,
    (Mor.gc (f ⊗ₐ g)).l_iSup]
  simp only [Sb.pair_rect, Sb.push_tensor, gt_pullScore, Mor.push_pull]

variable (f)

public lemma pairSingLaw_tensor (f : Mor X Y) (g : Mor Z W) :
    pairSingLaw (F.tensor H) (G.tensor K) (f ⊗ₐ g) =
      pairSingLaw F G f ∗ pairSingLaw H K g := by
  have hp := f.factor_epic.tensor g.factor_epic
  have hi := f.range.incl_monic.tensor g.range.incl_monic
  have h : f.factor ⊗ₐ g.factor ≫ₐ f.range.incl ⊗ₐ g.range.incl = f ⊗ₐ g := by
    rw [tMap_seq_tMap, Mor.factor_incl, Mor.factor_incl]
  rw [← h, SingProof.factor _ _ hp hi, Mor.Epic.pushScore_tensor,
    Mor.Monic.pullScore_tensor, Score.tensor, Score.tensor, IndepPair.pairLaw_tensor]
  rfl

namespace SingProof

lemma tensorLaw (f : Mor X Y) (g : Mor Z W) :
    singLaw (F.tensor H) (G.tensor K) (f ⊗ₐ g) =
      singLaw F G f ∗ singLaw H K g := by
  unfold singLaw
  rw [pairSingLaw_tensor]
  unfold Measure.conv
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  change x.1.1 + x.2.1 - (x.1.2 + x.2.2) = x.1.1 - x.1.2 + (x.2.1 - x.2.2)
  ring

lemma spectator (t : ℝ) :
    singCall (F.tensor H) (G.tensor H) (f ▷ₐ Z) t =
      len C Z * singCall F G f t := by
  change callPayoff (singLaw _ _ (f ⊗ₐ aid Z)) _ = _
  rw [tensorLaw, Measure.conv_comm, aidLaw, Measure.conv_smul_left, Measure.dirac_zero_conv,
    callPayoff_smul_measure, ENNReal.toReal_ofReal ((len C).nonneg _)]

end SingProof
end

namespace SingProof

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hu : Integrable id μ) (hv : Integrable id ν)

include hu

lemma pos (t : ℝ) : 0 < callPayoff μ t ↔ 0 < μ (Ioi t) := by
  rw [callPayoff, integral_pos_iff_support_of_nonneg (fun a => le_max_right (a-t) 0)
    (integrable_hinge hu t)]
  have : Function.support (fun x => max (x - t) 0) = Ioi t := by
    ext x
    simp
  rw [this]

include hv in
lemma pos_conv {x y} (hx : 0 < callPayoff μ x) (hy : 0 < callPayoff ν y) :
    0 < callPayoff (μ ∗ ν) (x+y) := by
  rw [pos (integrable_id_conv hu hv), Measure.conv,
    Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have h : Ioi x ×ˢ Ioi y ⊆ (fun p => p.1 + p.2) ⁻¹' Ioi (x+y) :=
    fun p hp => show x+y < p.1+p.2 from add_lt_add hp.1 hp.2
  refine lt_of_lt_of_le ?_ (measure_mono h)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((pos hu _).mp hx).ne' ((pos hv _).mp hy).ne'
end SingProof

open SingProof

public instance singAPI : SingAPI C where
  pairSingLaw_factor := factor
  pairSingLaw_aid := pairAid
  pairSingLaw_iso F G e :=
    uniq _ _ _ fun x y => Score.pairLaw_real_Ici_prod_Ici _ _ _ _
  singLaw_mass := mass
  singLaw_zero F G := by
    rw [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff, mass, Length.rk_zero]
  singLaw_neg F G f := by
    have h : pairSingLaw F G (-f) = pairSingLaw F G f :=
      uniq _ _ _ fun x y => by rw [pairSingLaw_real, Mor.neg_push]
    rw [singLaw, singLaw, h]
  singLaw_aid := aidLaw
  singLaw_const := constLaw
  singLaw_iso F G e d f := by rw [singLaw, singLaw, iso]
  singLaw_scale := scaleLaw
  singLaw_ceiling_iff := ceiling
  singLaw_tensor F G H K := tensorLaw F G H K
  singLaw_integrable := first
  singCall_integral _ _ := integralGap _ _
  singCall_integrable := intGap
  singCall_eq_zero_iff hF hG f t := by
    rw [← ceiling, singCall, le_antisymm_iff, and_iff_left (callPayoff_nonneg ..),
      ← not_lt, pos (first hF hG f), not_lt, nonpos_iff_eq_zero]
  singCall_add := addGap
  singCall_seq := seqGap
  singCall_tensor hF hG hH hK _ _ _ _ hf hg := by
    rw [singCall, tensorLaw]
    exact pos_conv (first hF hG _) (first hH hK _) hf hg
  singCall_spectator F G H f := spectator F G H f

end OAI.NumberTheory.Langlands
