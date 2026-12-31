module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Passive.PassiveLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Passive.PassiveBr
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Padding compatibility with the gauge and Return I
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac

namespace Passive

open CategoryTheory.Langlands

variable {B : Base} (P : B.R.Bundle) {w : ℝ} {H : HB B.R w}
  {G : Type} [Finite G] {S : SectorRay B G}

private lemma slice (x y) :
    (H.pad P).slice x y = aid _ ⊗ₐ H.slice x y := (tMap_sub ..).symm

lemma gauge {c} {L} (g : H.Gauge S c L) :
    (H.pad P).Gauge S c (P.form.tensor L) where
  lower x y hx h hy := by
    rw [slice]
    dsimp [HB.pad]
    rw [← P.tensor_form, ← Form.tensor_vadd]
    exact P.form.integral_aid.tensor (g.lower x y hx h hy)
  upper x y hx h hy := by
    rw [slice]
    dsimp [HB.pad]
    rw [← P.tensor_form, ← Form.tensor_vadd]
    exact P.form.integral_aid.tensor (g.upper x y hx h hy)

variable [B.Valid] [NeutralTensor B.R] [TwistAPI]
  (un : GaugeUnique B) (hp : P.Neutral) (hr : P.rank = 1)
include un hp hr

theorem twist (L : H.Law) (g : S.Good) (c) :
    ((H.pad P).twist S c).form = (P.tensor (H.twist S c)).form := by
  have k := law P hp hr L
  apply un k g (TwistAPI.translation k g c).gauge
  rw [← P.tensor_form]
  exact gauge P (TwistAPI.translation L g c).gauge

variable [∀ v : B.R.Place, v.canSpec.Good]

theorem back (L : H.Law) (g : S.Good) {p c U s t d ε} (h : Back H S p c U s t d ε) :
    Back (H.pad P) S p c (.tensor ⊤ U) s t d ε where
  pos := h.pos.trans_eq (rank_pad P _ hr).symm
  rational := by
    rw [← Bundle.rational_form, twist P un hp hr L g, Bundle.rational_form]
    exact P.rational_top.tensor h.rational
  cheap := by
    rw [rank_pad P _ hr, ← Bundle.d_form, twist P un hp hr L g,
      Bundle.d_form, d_pad P hp hr h.rational]
    exact h.cheap
  close := by
    simp only [CloseTo, HB.pad, sp, Specialization.sp_rgt,
      ← Place.rgt_inf, Place.len_rgt, hr, one_mul]
    exact h.close

theorem build : Padding B P where
  law := law P hp hr
  local_law := local_law P
  bracket := bracket P hr
  twist := twist P un hp hr
  ret L g ret δ hδ hδ' := by
    obtain ⟨W,hW,r⟩ := ret δ hδ hδ'
    refine ⟨W,hW,fun M hM => ?_⟩
    obtain ⟨p,hp₁,hp₂,R,c,hR,hc,U,hU⟩ := r M hM
    exact ⟨p,hp₁,hp₂,R,c,hR,hc,_,back P un hp hr (L W (by positivity)) g hU⟩

end Passive
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
