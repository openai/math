module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PackKit
public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Pixel restriction, common refinement and rotation

Used in angular synthesis to change pixel systems and/or slots.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel

open _root_.MeasureTheory

variable {K : Sky} {S : Static} {F : Surface K S}
variable {X Y : Shape K} (p : Pixel X)
variable {A : Alphabet}

private theorem slice_scalar {ι : Type} [Fintype ι] (v : ι → ℝ)
    (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hs : x = ∑ i, v i) (hv : ∀ i, v i ≠ 0 → v i = x) :
    y = ∑ i, min y (v i) := by
  have e (i : ι) : min y (v i) = (y / x) * v i := by
    rcases eq_or_ne (v i) 0 with hi|hi
    · rw [hi, mul_zero, min_eq_right hy]
    · have hix := hv i hi
      rw [hix] at hi ⊢
      rw [min_eq_left hyx, div_mul_cancel₀ _ hi]
  simp_rw [e]
  rw [← Finset.mul_sum, ← hs]
  rcases eq_or_ne x 0 with hx|hx
  · rw [hx, mul_zero]
    exact le_antisymm (hyx.trans_eq hx) hy
  · rw [div_mul_cancel₀ _ hx]


/-- Keep the pane labels but restrict the pieces to a starting subslot.
In particular, this allows localization by a second pixel partition. -/
@[expose] def crop (h : Y.Starts X) : Pixel Y where
  pane := p.pane
  shape i := ⟨Y.side, Y.thick ⊓ (p.shape i).thick⟩
  partition := {
    side := fun _ => rfl
    mask i := by
      filter_upwards [h, p.partition.mask i] with z hz hi
      change min (Y.thick z) ((p.shape i).thick z) ≠ 0 →
        min (Y.thick z) ((p.shape i).thick z) = Y.thick z
      rcases eq_or_ne ((p.shape i).thick z) 0 with he|he
      · rw [he, min_eq_right (Y.thick.nonneg_apply z)]
        exact fun e => (e rfl).elim
      · rw [hi he, min_eq_left hz]
        exact fun _ => rfl
    ae := by
      filter_upwards [h, p.partition.ae, ae_all_iff.mpr p.partition.mask] with z hz hs hi
      exact slice_scalar _ _ _ (Y.thick.nonneg_apply z) hz hs hi
  }

theorem crop_starts (h : Y.Starts X) (i : p.pane) :
    ((p.crop h).shape i).Starts (p.shape i) :=
  .of_forall fun _ => min_le_right _ _

theorem crop_thick (h : Y.Starts X) (i : p.pane) (z : K.Z) :
    ((p.crop h).shape i).thick z = min (Y.thick z) ((p.shape i).thick z) := rfl


theorem crop_mask (h : Y.Mask X) (i : p.pane) :
    ((p.crop h.starts).shape i).Mask (p.shape i) := by
  filter_upwards [h, (p.partition.mask i).starts] with z hy hi
  rw [p.crop_thick]
  rcases eq_or_ne (Y.thick z) 0 with he|he
  · rw [he, min_eq_left ((p.shape i).thick.nonneg_apply z)]
    exact fun h => (h rfl).elim
  · rw [hy he, min_eq_right hi]
    exact fun _ => rfl

/-- A point in both literal supports, for any non-null intersection. -/
theorem crop_nonempty (h : Y.Starts X) (i : p.pane)
    (hi : 0 < ((p.crop h).shape i).mass) :
    ∃ z, Y.thick z ≠ 0 ∧ (p.shape i).thick z ≠ 0 := by
  by_contra! bad
  apply ne_of_gt hi
  apply (Side.mass_eq_zero_iff ..).mpr
  refine .of_forall fun z => ?_
  rw [p.crop_thick, Pi.zero_apply]
  rcases eq_or_ne (Y.thick z) 0 with he|he
  · rw [he, min_eq_left ((p.shape i).thick.nonneg_apply z)]
  · rw [bad z he, min_eq_right (Y.thick.nonneg_apply z)]


variable (hf : F.SlotLaw)
include hf

theorem proj_crop (h : Y.Starts X) (i : p.pane) :
    ((p.crop h).proj F i).comp (F.crop h) = (F.crop (p.crop_starts h i)).comp (p.proj F i) := by
  unfold proj Surface.proj Surface.res
  rw [← hf.crop_trans, ← hf.crop_trans]

theorem crop_fuse (h : Y.Starts X) (x : ∀ i, (F.slot (p.shape i)).Flag A) :
    (F.crop h).flag (p.fuse F x) =
      (p.crop h).fuse F (fun i => (F.crop (p.crop_starts h i)).flag (x i)) := by
  apply (p.crop h).flag_ext hf
  intro i
  erw [(p.crop h).proj_fuse hf, ← Beam.flag_comp, p.proj_crop hf, Beam.flag_comp, p.proj_fuse hf]

theorem crop_paint (h : Y.Starts X) (x : p.pane → S.Flag A) :
    (F.crop h).flag (p.paint F x) = (p.crop h).paint F x := by
  unfold paint
  rw [p.crop_fuse hf]
  simp


theorem d1_le_of_proj {x y : (F.slot X).Flag A} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, 0 < (p.shape i).mass →
      ((p.proj F i).flag x).d1 ((p.proj F i).flag y) ≤ ε) : x.d1 y ≤ ε := by
  rw [(p.split hf).d1_eq]
  exact p.sum_le hf hε h

theorem dist_le_of_proj {x y : (F.slot X).Flag A} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, 0 < (p.shape i).mass →
      dist ((p.proj F i).flag x) ((p.proj F i).flag y) ≤ ε) : dist x y ≤ ε := by
  apply le_of_sq_le_sq _ hε
  rw [(p.split hf).dist_sq_eq]
  exact p.sum_le hf (sq_nonneg _) fun i hi => pow_le_pow_left₀ dist_nonneg (h i hi) _

/-- Compare paintings on two pixel systems via intersecting literal supports.
No fee or resolution assumption here. -/
theorem dist_paint_cross (q : Pixel X)
    (x : p.pane → S.Flag A) (y : q.pane → S.Flag A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j z, (p.shape i).thick z ≠ 0 → (q.shape j).thick z ≠ 0 → dist (x i) (y j) ≤ ε) :
    dist (p.paint F x) (q.paint F y) ≤ ε := by
  apply p.dist_le_of_proj hf hε
  intro i _
  rw [p.proj_paint hf]
  let m := (p.partition.mask i).starts

  change dist _ ((F.crop m).flag _) ≤ _
  rw [q.crop_paint hf, ← (q.crop m).paint_const hf]
  apply (q.crop m).dist_paint_le' hf hε
  intro j hj
  obtain ⟨z, h₁, h₂⟩ := q.crop_nonempty m j hj
  exact h i j z h₁ h₂

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {A : Alphabet}

section

variable {R : Rack} (g h : Equiv.Perm A)

theorem pull_trans : pull (g.trans h) = (pull h).trans (pull g) := rfl

theorem pull_one : pull (1 : Equiv.Perm A) = .refl A := rfl

variable (x y : R.Flag A)

theorem rename_trans :
    rename (g.trans h) x = rename g (rename h x) := R.run_trans (pull h) (pull g) x

theorem rename_one : rename 1 x = x := R.run_refl ..

theorem rename_inRange {a b : ℝ} (hx : x.InRange a b) :
    (rename g x).InRange a b := R.run_inRange _ hx

theorem rename_add :
    rename g (x + y) = rename g x + rename g y := R.run_add ..

theorem rename_clip (a b : ℝ) :
    rename g (x.clip a b) = (rename g x).clip a b := by
  simp [rename, Score2.clip]

theorem d1_rename : (rename g x).d1 (rename g y) = x.d1 y := R.d1_run ..

theorem dist_rename : dist (rename g x) (rename g y) = dist x y := R.dist_run ..

end


variable {K : Sky} {S : Static} {F : Surface K S}

theorem flag_rename {X Y : Screen S} (b : Beam X Y) (g : Equiv.Perm A) (x : X.Flag A) :
    b.flag (rename g x) = rename g (b.flag x) := b.flag_run ..

theorem play_rename (X : Screen S) (g : Equiv.Perm A) (x : S.Flag A) :
    X.play (rename g x) = rename g (X.play x) := X.play_run ..

namespace Pixel

variable {X Y : Shape K} (p : Pixel X)
variable (hf : F.SlotLaw) (g h : p.pane → Equiv.Perm A) (x y : (F.slot X).Flag A)
include hf

theorem proj_rotate (i : p.pane) :
    (p.proj F i).flag (p.rotate g x) = rename (g i) ((p.proj F i).flag x) := p.proj_fuse hf _ _

theorem rotate_trans :
    p.rotate (fun i => (g i).trans (h i)) x = p.rotate g (p.rotate h x) := by
  apply p.flag_ext hf
  intro i
  simp only [proj_rotate _ hf, rename_trans]

theorem rotate_const (e : Equiv.Perm A) :
    p.rotate (fun _ => e) x = rename e x := by
  apply p.flag_ext hf
  intro i
  rw [p.proj_rotate hf, flag_rename]

theorem rotate_one : p.rotate (fun _ => 1) x = x := by
  rw [p.rotate_const hf, rename_one]

theorem rotate_inRange {a b : ℝ} (hx : x.InRange a b) :
    (p.rotate g x).InRange a b := by
  rw [(p.split hf).inRange_iff] at *
  intro i
  rw [p.proj_rotate hf]
  exact rename_inRange _ _ (hx i)


theorem rotate_add :
    p.rotate g (x+y) = p.rotate g x + p.rotate g y := by
  apply p.flag_ext hf
  intro i
  simp only [p.proj_rotate hf, p.proj_add hf, rename_add]

theorem rotate_clip (a b : ℝ) :
    p.rotate g (x.clip a b) = (p.rotate g x).clip a b := by
  apply p.flag_ext hf
  intro i
  simp only [p.proj_rotate hf, Score2.clip, Beam.flag_sup_constant, Beam.flag_inf_constant]
  exact rename_clip ..

theorem rotate_paint (d : p.pane → S.Flag A) :
    p.rotate g (p.paint F d) = p.paint F (fun i => rename (g i) (d i)) := by
  apply p.flag_ext hf
  intro i
  simp only [p.proj_rotate hf, p.proj_paint hf, play_rename]

theorem d1_rotate : (p.rotate g x).d1 (p.rotate g y) = x.d1 y := by
  rw [(p.split hf).d1_eq, (p.split hf).d1_eq x]
  simp only [p.proj_rotate hf, d1_rename]

theorem dist_rotate :
    dist (p.rotate g x) (p.rotate g y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,
    (p.split hf).dist_sq_eq, (p.split hf).dist_sq_eq x]
  simp only [p.proj_rotate hf, dist_rename]

set_option backward.isDefEq.respectTransparency.types false in
theorem crop_rotate (hst : Y.Starts X) :
    (F.crop hst).flag (p.rotate g x) = (p.crop hst).rotate g ((F.crop hst).flag x) := by
  apply (p.crop hst).flag_ext hf
  intro i
  simp_rw [(p.crop hst).proj_rotate hf, ← Beam.flag_comp, p.proj_crop hf, Beam.flag_comp,
    p.proj_rotate hf, flag_rename]


/-- Rotation surcharge in absolute units, with no tight splitting-loss control. -/
theorem toll_rotate_le (hX : X.Regular) (hp : ∀ i, (p.shape i).Regular)
    {R b : ℝ} (hr : -R ≤ b) (hx : x.InRange (-R) b) :
    (F.fee X).toll R (p.rotate g x) ≤
      (F.fee X).toll R x + ↑((b+R) * ((∑ i, (p.shape i).energy) + X.mass * X.otherMass)) := by
  have cmp := hf.toll_relabel_le p.partition hX hp hr hx (p.rotate_inRange hf g x hx)
    (fun i => pull (g i)) (p.proj_rotate hf g x)
  refine cmp.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left ?_ (by linarith))))
  rw [Shape.overhead, Finset.sum_add_distrib]
  exact (sub_le_self _ X.energy_nonneg).trans (add_le_add le_rfl p.partition.sum_spread_le)

end Pixel
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
