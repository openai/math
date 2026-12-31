module

public import OAI.NumberTheory.Langlands.GradeMap
public import OAI.NumberTheory.Langlands.GradingVertical
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.Score.Concavity
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.GradeSys.FlatEstimate
import Mathlib.Topology.Algebra.Order.Field

/-!
# Depth prefixes in limiting windows

Two consequences of long gradings:
* A graded cut is orthogonal, in the sense of `UnitDepth.Flat`,
  to repeated vertical depth.
* The grading of a prefix behaves like an element from a boolean
  factor, for purposes of distributivity.

Also, whether or not the grading is long, it preserves all meets with
prefix cuts.
-/

@[expose] public section

noncomputable section

open Filter (Tendsto)

namespace OAI.NumberTheory.Langlands

variable {I : Type*} {U : UFrame I}
  {w v : I → PosReal} (X : GradeSeq U)

namespace GradeSeq

theorem tendsto_win_mass (w : I → PosReal) :
    Tendsto (fun i => (X.sys i).mass) U.f (nhds (X.win w).mass) :=
  (X.win w).tendsto_mass.congr (fun i => (X.sys i).rk_top (w i))

theorem tendsto_inv_mul_mass {D : WidthDiv U w v} (h : D.Long) :
    Tendsto (fun i => ((D.n i : ℕ) : ℝ)⁻¹ * (X.sys i).mass) U.f (nhds 0) := by
  have ht : Tendsto (fun i => ((D.n i : ℕ) : ℝ)⁻¹) U.f (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h)
  simpa only [zero_mul] using ht.mul (X.tendsto_win_mass w)

/-- Normalized depth in the limiting window. -/
def unitDepth (w : I → PosReal) : UnitDepth (X.win w).lat where
  pref q := (X.win w).lim (fun i => ((X.sys i).unitDepth (w i)).pref q)
  monotone _ _ h := (X.win w).lim.mono (.of_forall (fun i =>
    ((X.sys i).unitDepth (w i)).monotone h))
  zero := ((X.win w).lim.congr (.of_forall
    (fun i => ((X.sys i).unitDepth (w i)).zero))).trans (map_bot _)
  one := ((X.win w).lim.congr (.of_forall
    (fun i => ((X.sys i).unitDepth (w i)).one))).trans (map_top _)
  len {q} h h' :=
    tendsto_nhds_unique ((X.win w).tendsto_rk _)
      (((X.win w).tendsto_mass.const_mul q).congr (fun i =>
        (((X.sys i).unitDepth (w i)).len h h').symm))

theorem pref_lim (w : I → PosReal) (q : ℝ) :
    (X.unitDepth w).pref q =
      (X.win w).lim (fun i => (X.sys i).pref (w i) (q * (w i).val)) := rfl

variable {X} {Y : GradeSeq U}

theorem Hom.copy_pref (H : X.Hom Y) (w : I → PosReal) (q : ℝ) :
    H.copyHom w ((X.unitDepth w).pref q) = (Y.unitDepth w).pref q := by
  rw [pref_lim, pref_lim, H.copyHom_lim]
  exact RankLimit.congr _ (.of_forall (fun i => (H.atIndex i).copy_pref ..))

variable (X)

theorem grade_inf_pref (D : WidthDiv U w v) (x : (X.win w).lat) (q : ℝ) :
    X.gradeMono D (x ⊓ (X.unitDepth w).pref q) =
      X.gradeMono D x ⊓ X.gradeMono D ((X.unitDepth w).pref q) := by
  obtain ⟨x, rfl⟩ := (X.win w).lim_surjective x
  rw [pref_lim, ← map_inf, gradeMono_lim, gradeMono_lim, gradeMono_lim, ← map_inf]
  apply RankLimit.congr
  refine D.eventually_eq.mono (fun i h => funext (fun a => Weight.ext ?_))
  exact ((X.sys i).layer_inf_pref (WidthEq.fits h a) (x i) (q * (w i).val)).trans
    (congrArg (_ ⊓ ·) ((X.sys i).layer_pref (WidthEq.fits h a) _).symm)

/-- At the limit, layers are flat on average. -/
theorem flat_grade {D : WidthDiv U w v} (h : D.Long) (x : (X.win w).lat) :
    ((X.unitDepth v).post
      ((X.win v).repeatHom D.batch).toRankMono).Flat (X.gradeMono D x) := by
  intro q hq hq'
  change rk (_ ⊓ (X.win v).repeatHom D.batch ((X.unitDepth v).pref q)) = _
  obtain ⟨x, rfl⟩ := (X.win w).lim_surjective x
  rw [pref_lim, gradeMono_lim, CutSeq.repeatHom_lim, ← map_inf, ← sub_eq_zero, ← abs_eq_zero]
  apply le_antisymm _ (abs_nonneg _)
  let Z := (X.win v).power D.batch
  exact le_of_tendsto_of_tendsto
    ((Z.tendsto_rk _).sub ((Z.tendsto_rk _).const_mul q)).abs
    (X.tendsto_inv_mul_mass h) (D.eventually_eq.mono (fun i hi =>
      (X.sys i).flat_error hi (x i) hq hq'))

theorem grade_pref_distrib {D : WidthDiv U w v} (h : D.Long) (q : ℝ)
    (y z : ((X.win v).power D.batch).lat) :
    let x := X.gradeMono D ((X.unitDepth w).pref q)
    (x ⊔ z) ⊓ (y ⊔ z) = x ⊓ y ⊔ z := by
  dsimp only
  apply le_antisymm _ (sup_le (inf_le_inf le_sup_left le_sup_left)
    (le_inf le_sup_right le_sup_right))
  let Z := (X.win v).power D.batch
  obtain ⟨y, rfl⟩ := Z.lim_surjective y
  obtain ⟨z, rfl⟩ := Z.lim_surjective z
  rw [pref_lim, gradeMono_lim]
  simp only [Z, ← map_sup, ← map_inf]
  exact Z.lim_le_of_error (X.tendsto_inv_mul_mass h) (D.eventually_eq.mono (fun i hi =>
    (X.sys i).pref_distrib_error hi _ (y i) (z i)))

end GradeSeq

namespace CutSeq

theorem repeat_distrib (Z : CutSeq U) (B : Batch U) (x : Z.lat)
    (h : ∀ y z, (x ⊔ z) ⊓ (y ⊔ z) = x ⊓ y ⊔ z) (y z : (Z.power B).lat) :
    (Z.repeatHom B x ⊔ z) ⊓ (y ⊔ z) = Z.repeatHom B x ⊓ y ⊔ z := by
  obtain ⟨x, rfl⟩ := Z.lim_surjective x
  obtain ⟨y, rfl⟩ := (Z.power B).lim_surjective y
  obtain ⟨z, rfl⟩ := (Z.power B).lim_surjective z
  simp only [repeatHom_lim, ← map_sup, ← map_inf]
  apply Z.lim_power_eq
  intro s
  have e := h (Z.lim (Z.column B y s)) (Z.lim (Z.column B z s))
  simp only [← map_sup, ← map_inf] at e
  exact e

theorem Map.power_inf {X Y : CutSeq U} (f : Map X Y) (B : Batch U) (x : X.lat)
    (h : ∀ z, f.map (z ⊓ x) = f.map z ⊓ f.map x) (z : (X.power B).lat) :
    (f.power B).map (z ⊓ X.repeatHom B x) =
      (f.power B).map z ⊓ (f.power B).map (X.repeatHom B x) := by
  obtain ⟨x, rfl⟩ := X.lim_surjective x
  obtain ⟨z, rfl⟩ := (X.power B).lim_surjective z
  simp only [repeatHom_lim, ← map_inf, map_lim]
  apply Y.lim_power_eq
  intro s
  have e := h (X.lim (X.column B z s))
  simp only [← map_inf, map_lim] at e
  exact e

end CutSeq

namespace Score

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {F G H : Score L}

-- Equality in pair superadditivity in a distributivity case: the
-- intersections with the first score survive projection modulo a cut.
private theorem pair_ind_distrib (hf : F.L1) (hg : G.L1) (x : L)
    (hd : ∀ s t, (F.ge s ⊔ x) ⊓ (G.ge t ⊔ x) = F.ge s ⊓ G.ge t ⊔ x) :
    (F + G).pair (.ind x) = F.pair (.ind x) + G.pair (.ind x) := by
  have h : x ≤ ⊤ := le_top
  have he : (F + G).slice h = F.slice h + G.slice h := by
    apply le_antisymm (slice_add_le_add_slice F G x)
    refine le_iff_gt.mpr (fun t => ?_)
    rw [gt_add, gt_slice]
    refine iSup₂_le (fun p hp => ?_)
    rw [ge_slice, ge_slice, RankIcc.le_def]
    simp only [RankIcc.val_inf, RankIcc.val_cut, inf_top_eq]
    rw [hd, gt_add]
    exact sup_le_sup (le_iSup₂_of_le p hp le_rfl) le_rfl
  have hm := mean_slice (hf.add hg) h
  rw [he, mean_add (hf.slice h) (hg.slice h), mean_slice hf, mean_slice hg,
    pair_ind_top, pair_ind_top, pair_ind_top, mean_add hf hg] at hm
  linarith

open MeasureTheory in
theorem pair_add_of_distrib (hf : F.L2) (hg : G.L2) (hh : H.L2)
    (hd : ∀ r s t,
      (F.ge s ⊔ H.ge r) ⊓ (G.ge t ⊔ H.ge r) = F.ge s ⊓ G.ge t ⊔ H.ge r) :
    (F + G).pair H = F.pair H + G.pair H := by
  obtain ⟨i, ef⟩ := hf.pair_by_layer hh
  obtain ⟨j, eg⟩ := hg.pair_by_layer hh
  rw [ef, eg, ((hf.add hg).pair_by_layer hh).2, ← integral_add i j]
  refine integral_congr_ae (.of_forall (fun r => ?_))
  change (F + G).pairLayer H r = F.pairLayer H r + G.pairLayer H r
  rw [pairLayer, pairLayer, pairLayer, pair_ind_distrib hf.l1 hg.l1 _ (hd r),
    sub_add_sub_comm, mean_add hf.l1 hg.l1, ite_add_ite, add_zero]

end Score

namespace RankMono

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (f : RankMono L M)

private theorem ge_scale_pos (F : Score L) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (F.scale a).ge s = F.ge (s/a) := by
  rw [← (F.realizes.scale ha.le).cut_ge, ← F.realizes.cut_ge]
  congr 1
  ext
  exact (div_le_iff₀' ha).symm

theorem drop_pair (hf : f.scale = 1) (V Y Z : Score2 L)
    (hmeet : ∀ s y, f (y ⊓ V.ge s) = f y ⊓ f (V.ge s))
    (hd : ∀ s (y z : M),
      (f (V.ge s) ⊔ z) ⊓ (y ⊔ z) = f (V.ge s) ⊓ y ⊔ z)
    (hz : V.pair Z = 0)
    {a : ℝ} (ha : 0 < a) :
    Z.pair (V.scale a + Y) ≤ (f.mapScore2 Z).pair (f.mapScore2 Y) := by
  have hm' (s : ℝ) (y : L) :
      f ((V.scale a).ge s ⊓ y) = f ((V.scale a).ge s) ⊓ f y := by
    rw [inf_comm _ y, Score2.toScore_scale, ge_scale_pos _ ha, hmeet, inf_comm]
  have hd' (s : ℝ) (y z : M) :
      (f ((V.scale a).ge s) ⊔ z) ⊓ (y ⊔ z) = f ((V.scale a).ge s) ⊓ y ⊔ z := by
    rw [Score2.toScore_scale, ge_scale_pos _ ha, hd]
  rw [Score.pair_comm Z.toScore, Score.pair_comm (f.mapScore2 Z).toScore]
  have h := f.pair_le ((V.scale a).l2.add Y.l2) Z.l2
  rw [hf, one_mul,
    f.mapScore_add (fun s _ => hm' s _),
    Score.pair_add_of_distrib (f.l2_mapScore (V.scale a).l2) (f.l2_mapScore Y.l2)
      (f.l2_mapScore Z.l2) (fun _ s _ => hd' s _ _),
    f.pair_mapScore (fun s _ => hm' s _), Score2.toScore_scale, Score.scale_pair _ _ ha.le,
    hz, mul_zero, mul_zero, zero_add] at h
  exact h

end RankMono

end OAI.NumberTheory.Langlands
