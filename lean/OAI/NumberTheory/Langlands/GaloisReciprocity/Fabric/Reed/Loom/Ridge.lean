module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Blend
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Depth addition: blend below response panel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

theorem ridge (X : Shape c.sky) (x : L.Pan X.side i) :
    ∃ v : L.Cut X i, ∀ a, x ≤ L.facet X.side a ↔ a ≤ v := by
  let := Ranked.metricSpace (L.Cut X i)
  have := RankMetric.supConvergenceClass (L.Cut X i)
  let Z := {a : L.Cut X i // x ≤ L.facet X.side a}
  have : Nonempty Z := ⟨⟨⊥, by rw [facet_bot]; exact le_top⟩⟩
  have : IsDirectedOrder Z := by
    constructor
    intro a b
    refine ⟨⟨a.val ⊔ b.val, ?_⟩, le_sup_left, le_sup_right⟩
    rw [facet_sup]
    exact le_inf a.property b.property
  have hl : LipschitzWith ⟨X.mass, X.mass_nonneg⟩ (L.facet X.side (X := X) (i := i)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [dist_eq_rdist, rdist, facet_gap]
    rw [← mul_add, add_comm (gap b a)]
    exact le_rfl
  let v := ⨆ z : Z, z.val
  have hv : x ≤ L.facet X.side v := by
    apply ge_of_tendsto' ((hl.continuous.tendsto v).comp
      (tendsto_atTop_iSup (f := fun z : Z => z.val) (fun _ _ h => h)))
    exact fun z => z.property
  exact ⟨v, fun a =>
    ⟨fun ha => le_iSup (fun z : Z => z.val) ⟨a,ha⟩, fun h => hv.trans ((L.facet_le _).mpr h)⟩⟩

theorem facet_early (X : Shape c.sky) (t : ℝ) :
    L.facet s (L.base.early X t (A := i)) = L.depth s (X.head t).thick i := by
  rw [Surface.early, facet_into, facet_top]

private theorem layer_le (X : Shape c.sky) (d e : S.Flag i) (v : L.Cut X i)
    (h : ∀ a b : ℝ, L.base.early X (a + b) ⊓ (L.base.slot X).st (d.ge a ⊓ e.ge b) ≤ v) :
    L.base.layer X (d + e) ≤ v := by
  rw [Surface.layer_eq_depth, (L.law.isAge X).depth_eq_gt, Score2.toScore_add,
    Score.gt_add]
  refine iSup_le ?_
  rintro ⟨u,t⟩
  apply iSup_le
  intro hw
  change 0 < u + t at hw
  rw [L.law.ge_age, Screen.ge_play, Surface.early, ← L.law.into_crop, L.law.into_le,
    Beam.cut_st, ← Screen.ge_play]
  refine le_trans (Score.ge_le_gt _ (show -u < t by linarith)) ?_
  rw [Screen.play_add, Score2.toScore_add, Score.gt_add]
  refine iSup_le ?_
  rintro ⟨a,b⟩
  apply iSup_le
  intro hab
  rw [Screen.ge_play, Screen.ge_play, ← Screen.st_inf, ← Beam.cut_st (L.base.crop (X.head_starts _)),
    ← L.law.into_le, L.law.into_crop]
  exact (inf_le_inf_right _ (L.law.monotone_early X hab.le)).trans (h a b)

omit [Kit] [B.Valid] [House T] [c.Valid] in
private theorem head_le (X : Shape c.sky) (a b : ℝ) :
    (X.head (a+b)).thick ≤ (X.head a).thick + (X.head b).thick := by
  intro z
  rw [Profile.add_apply, X.thick_head, X.thick_head, X.thick_head, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (X.thick.nonneg _)
  grind

private theorem blend_rect (X : Shape c.sky) (a b : ℝ) (x : L.Cut X i) (y : L.Cut X j) :
    L.blend s (L.facet s (L.base.early X a ⊓ x)) (L.facet s (L.base.early X b ⊓ y)) ≤
      L.facet s (L.base.early X (a+b) ⊓
        ((L.base.slot X).push (.left i j) x ⊓ (L.base.slot X).push (.right i j) y)) := by
  simp only [facet_inf, facet_early]
  rw [sup_blend, blend_sup, blend_depth, facet_left, facet_right]
  refine sup_le (sup_le (le_sup_of_le_left ?_) ?_) ?_
  · exact letter_anti ((s.form_ae_le _ _).mpr (Filter.Eventually.of_forall (head_le X a b)))
  · exact le_sup_of_le_right (le_sup_of_le_right (L.blend_mono le_top le_rfl))
  · exact le_sup_of_le_right (le_sup_of_le_left (L.blend_mono le_rfl le_top))

private theorem rect_le (X : Shape c.sky) (d : S.Flag i) (t : ℝ) :
    L.base.early X t ⊓ (L.base.slot X).st (d.ge t) ≤ L.base.layer X d := by
  simpa [L.law.ge_age, Surface.layer_eq_depth] using Screen.rectangle_le_depth (L.base.age X) d t

theorem blend_layer (X : Shape c.sky) (d : S.Flag i) (e : S.Flag j) :
    L.blend X.side (L.facet X.side (L.base.layer X d)) (L.facet X.side (L.base.layer X e)) ≤
      L.facet X.side (L.base.layer X (S.run (.left i j) d + S.run (.right i j) e)) := by
  obtain ⟨v, hv⟩ := L.ridge X
    (L.blend X.side (L.facet X.side (L.base.layer X d)) (L.facet X.side (L.base.layer X e)))
  rw [hv]
  apply L.layer_le
  intro a b
  rw [← hv, Screen.st_inf, Rack.ge_run, Rack.ge_run, Screen.st_push, Screen.st_push]
  refine le_trans (L.blend_mono ?_ ?_) (L.blend_rect X.side X a b _ _)
  · exact (L.facet_le _).mpr (L.rect_le ..)
  · exact (L.facet_le _).mpr (L.rect_le ..)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
