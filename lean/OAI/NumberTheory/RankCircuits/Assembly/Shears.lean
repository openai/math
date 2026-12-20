/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Letting

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


section shears

omit [PlaceAPI]

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} {V : C.Obj}
  {V' : HPrime → H.Obj}
variable {b k : ℝˢ} {X Y : V.Flag}

lemma clip_improves (hy : Y.box k) (m : G.Mod k) :
    (X.clip k m).nd Y ≤ X.nd Y := by
  nth_rw 1 [← hy.clip (mb:=m)]
  unfold Flag.nd Flag.clip Flag.clamp
  simp only [Flag.unitPt_inf,Flag.unitPt_sup]
  exact (Arena.Pt.d_inf ..).trans (Arena.Pt.d_sup ..)

/-- Both tails can be charged separately against the box-floor. -/
lemma shear_price [C.Compact] [W.Graded]
    (a : W.Bundle V V') (hx : X.box b) (hk : 0 ≤ k) (hb : k ≤ b)
    (mod : t.h.Mod b) (m : G.Mod k) :
    ∃ L H : V.Flag, L.box b ∧ H.box b ∧
      a.dg X ≤ₐ[G.res t.h.v] a.dg (X.clip k m) + a.dg L + a.dg H := by
  have mb : G.Mod b := by trop only [t.gaps,mod]
  have lo : (V.const (-k) m.neg).box b := (Flag.within_iff _ _ _ mb.neg mb).mpr
    ⟨Flag.const_mono (neg_le_neg hb),Flag.const_mono (by trop only [hk,hb])⟩
  have hi : (V.const k m).box b := (Flag.within_iff _ _ _ mb.neg mb).mpr
    ⟨Flag.const_mono (by trop only [hk,hb]),Flag.const_mono hb⟩
  refine ⟨_,_,hx.inf lo,(hx.sup lo).sup hi,?_⟩
  have p := a.dg_sort (hx.fits mod) (lo.fits mod)
  have med : (X ⊔ V.const (-k) m.neg).box b := hx.sup lo
  have q := a.dg_sort (med.fits mod) (hi.fits mod)
  rw [a.dg_const,Scale.res_neg,neg_mul] at p
  rw [a.dg_const] at q
  unfold Flag.clip Flag.clamp
  trop only [p,q]

end shears

namespace CalSlot
open ScaleSeq
variable [SQ.Passage] [SQ.PassagePlus]
variable {s : Slot} {N : Camp.main.G.R} {a : ℝ}


/-- A clipped competitor.

Drops both tails at essentially no increase in price,
uniformly for all cost competitors under a wide box.
Distances to the central box do not increase. -/
lemma prune (h : CalSlot z s N a) {b k : ℝˢ} (hk : 0 < k) (hb : k ≤ b)
    (m : deskScale.Mod b)
    {X : (z.main.X s).Flag} (hx : X.box b) :
    ∃ Z : (z.main.X s).Flag,
      Z.box k ∧
      (- (z.torque.body s 0).dg Z / N).val ≤ₐ[deskScale.v] (- (z.torque.body s 0).dg X / N).val ∧
      ∀ Y : (z.main.X s).Flag, Y.box k → Z.nd Y ≤ X.nd Y := by
  have mf : z.torque.f.Mod b := by trop only [m]
  have km : z.main.G.Mod k := by trop only [hk,hb,m]
  let Z := X.clip k km
  refine ⟨Z,Flag.clip_box hk.le, ?_, fun _ y => clip_improves y km⟩
  obtain ⟨L,H,l,t,c⟩ := shear_price (z.torque.body s 0) hx hk.le hb
    (by trop only [mf]) km
  let DG := fun X => ((z.torque.body s 0).dg X).val
  have c' : DG X ≤ₐ[z.torque.f.v] DG Z + DG L + DG H := by
    unfold DG Z
    rtrop only [c]
  have d : DG X - DG Z ≤ₐ[z.torque.f.v] 8*b*z.torque.tax s := by
    rw [show 8*b*_ = b*(4*z.torque.tax s) + b*(4*z.torque.tax s) by ring]
    exact AlmostLE.trans (by trop only [c'] : DG X - DG Z ≤ₐ[z.torque.f.v] DG L + DG H)
      ((z.torque.body_floor h.good (hk.trans_le hb) mf l).add
        (z.torque.body_floor h.good (hk.trans_le hb) mf t))
  have p : 0 < N.val := h.denom.pos
  have e := d.mul_right_nonneg (inv_pos.mpr p).le h.denom.regular
  rw [sub_mul] at e
  have r : 8*b*z.torque.tax s*N.val⁻¹ ≺ₐ[deskScale.v] 1 := by
    rw [SQ.Fixture.tax]
    trop only [p,m,h.tiny,z.torque.K_bounds]
  simp only [div_eq_mul_inv,neg_mul]
  unfold DG at e
  rtrop only [e,r]
