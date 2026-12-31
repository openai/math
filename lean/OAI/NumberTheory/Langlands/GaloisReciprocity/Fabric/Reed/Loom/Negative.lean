module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Warp
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Canvas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Envelope
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.WingMeet
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Negative stamps and their growth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (x : L.Cut X i)

private def back := L.inkOf X.side (L.dye X.side x)

private abbrev plume (u : ℝ) :=
  (L.r X.side).wing (L.facet X.side x) (L.answer x u)

private def nibWing (u : ℝ) := L.inkOf X.side (L.plume x u)

private theorem back_m (w : NNReal) :
    L.Marked X.side w (L.dye X.side x w) (L.back x w) :=
  L.inkOf_marked _ _ (L.dye_const X.side x w)

private theorem plume_m (u : ℝ) (w : NNReal) :
    L.Marked X.side w (L.plume x u w) (L.nibWing x u w) :=
  L.inkOf_marked _ _ ((T.const _).inf (A.Γ_const _ _ _) (L.dye_const X.side x w))

private abbrev amount (u : ℝ) :=
  (L.r X.side).bud (L.facet X.side x) u

private theorem amount_eq (u : ℝ) :
    L.amount x u =
      (L.flash x).pair (Score2.ind ((L.flash x).ge u)) - X.mass * rk x +
        u * rk (L.answer x u) := by
  let d := (L.flash x).ge u
  have k : L.tint X.side x (raw d) =
      ↑(L.amount x u + -u * rk (L.answer x u)) := by
    have h := Degree.IsOpt.degree_eq (L.win_flash x u)
    rw [rk_pred] at h
    exact h
  have h : L.mark X.side x d = ↑((L.flash x).pair (Score2.ind d)) :=
    ((L.mark _ _).opt_hn_ge u).tight.eq_pair_hn
  rw [mark_apply,k,colen_rk, ← EReal.coe_add,EReal.coe_eq_coe_iff] at h
  change _ = (L.flash x).pair (Score2.ind d) - _ + _
  linear_combination h

private theorem back_rank (w : ℝ) (hw : 0 < w) :
    rk (L.back x w) = w - L.amount x w := by
  let v : NNReal := ⟨w, hw.le⟩
  calc rk (L.back x w) = w - rk (L.dye X.side x v) := (L.back_m x v).rank
       _ = _ := by
        rw [dye,rk_stamp _ (L.ready X.side x) (show 0 < (v:ℝ) from hw)]
        rfl

private theorem rk_answer (u : ℝ) :
    rk (L.answer x u) = 1 - rk ((L.flash x).ge u) :=
  rk_raw _

private theorem back_bound (u w : ℝ) (hu : 0 < u) (hw : 0 < w) :
    rk (L.back x w) ≤ rk (L.back x u) + (w-u) * rk ((L.flash x).ge u) := by
  rw [L.back_rank x w hw,L.back_rank x u hu]
  have h : L.amount x u + (w-u) * rk (L.answer x u) ≤ L.amount x w :=
    (L.win_flash x u).le w
  rw [rk_answer] at h
  linear_combination h

private theorem nib_rank (hx : 0 < X.mass) (u w : ℝ) (hu : 0 < u) (hw : u ≤ w) :
    rk (L.nibWing x u w) =
      X.mass * (rk x - (L.fire x).pair (Score2.ind ((L.flash x).ge u))) +
        w * rk ((L.flash x).ge u) := by
  let v : NNReal := ⟨w,hu.le.trans hw⟩
  calc rk (L.nibWing x u w) = w - rk (L.plume x u v) := (L.plume_m x u v).rank
       _ = w - (L.amount x u + (w-u)*rk (L.answer x u)) :=
          congrArg (w - ·) (rk_wing (w := v) _ (L.ready X.side x) (L.win_flash x u) hu hw)
       _ = _ := by
          rw [amount_eq,rk_answer,fire,Score2.toScore_scale,Score.scale_pair _ _ (inv_nonneg.mpr hx.le),
            mul_sub X.mass,mul_inv_cancel_left₀ hx.ne']
          ring

private theorem nib_meet (u : ℝ) (hu : 0 < u) (ha : X.Apart Y)
    (w : NNReal) (hw : u + X.side.mass Y.thick ≤ w) :
    L.nibWing x u w ⊓ (L.deck X.side).read (⊤ : L.Cut Y i) w =
      (L.deck X.side).read (L.spatter Y ((L.flash x).ge u)) w := by
  have hm : X.side.mass Y.thick < w :=
    (lt_add_of_pos_left _ hu).trans_le hw
  have h : u + (tag X.side Y).mass ≤ w := by rw [mass_tag]; exact hw
  apply (((L.plume_m x u w).sup (L.read_dye X.side ⊤ hm)).eq
    (L.read_dye X.side _ hm)).mpr
  rw [dye,facet_top,dye,facet_spatter]
  exact wing_meet (L.fits X.side x) (L.ready X.side x)
    (apart_tag X.side ha) (native _ _) (L.win_flash x u) hu h

theorem negative (l : L.base.Lenses) (hx : 0 < X.mass) :
    Nonempty ((L.folio l).Negative x) := by
  refine ⟨{
    stamp := L.back x
    j t := L.nibWing x (t*X.mass)
    wide := ?_
    stamp_rad := ?_
    stamp_bound := ?_
    stamp_le := ?_
    eq_stamp := ?_
    j_rad := ?_
    meet := ?_
    rk_j := ?_ }⟩
  · intro w hw
    exact (L.back_m x ⟨w,(hx.trans hw).le⟩).unique (L.read_dye X.side x hw)
  · intro p v w h k
    apply (((L.back_m x ⟨w,h.le.trans k⟩).rad p ⟨v,h.le⟩).eq (L.back_m x _)).mpr
    exact (L.r X.side).stamped.rad k _ (L.ready X.side x).woven
  · intro t ht w hw
    change _ ≤ _ + _ * rk ((L.fire x).ge t)
    rw [L.fire_ge _ hx]
    exact L.back_bound x _ _ (mul_pos ht.1 hx) hw
  · intro t ht w hw
    apply ((L.back_m x ⟨w,(mul_pos ht.1 hx).le.trans hw⟩).le
      (L.plume_m x _ _)).mpr
    exact inf_le_right
  · intro t ht
    have hu := mul_pos ht.1 hx
    let v : NNReal := ⟨t*X.mass,hu.le⟩
    apply ((L.plume_m x v v).eq (L.back_m x v)).mpr
    exact wing_at _ (L.ready X.side x) hu (L.win_flash x _)
  · intro p t ht v w h k
    have hv := (mul_pos ht.1 hx).le.trans h
    apply le_of_eq
    apply (((L.plume_m x _ ⟨w,hv.trans k⟩).rad p ⟨v,hv⟩).eq (L.plume_m x _ _)).mpr
    exact wing_rad _ (L.ready X.side x).woven k _ _
  · intro t ht Y ha w hw
    have hu := mul_pos ht.1 hx
    have hw' := (add_nonneg hu.le (X.side.mass_nonneg _)).trans hw
    rw [Surface.reply,Beam.ge_flag]
    change _ = (L.deck X.side).read (L.spatter Y ((L.fire x).ge t)) _
    rw [L.fire_ge _ hx]
    exact L.nib_meet x _ hu ha ⟨w,hw'⟩ hw
  · intro t ht w hw
    change _ = X.mass * (rk x - (L.fire x).pair (Score2.ind ((L.fire x).ge t))) +
      _ * rk ((L.fire x).ge t)
    rw [L.fire_ge _ hx]
    exact L.nib_rank x hx _ _ (mul_pos ht.1 hx) hw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
