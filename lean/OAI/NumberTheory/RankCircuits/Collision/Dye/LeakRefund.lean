/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Square.WC.Free
public import OAI.NumberTheory.RankCircuits.Square.WC.Rebate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'}
  [H.Rolls] [W.Sound] [W.IsFree]

/-- If hot emissions land within a thick prefix, use rebate deficit
to control the cold pair. -/
theorem leak_refund
    {f g : X ⟶ₕ Y} {f' g' : X' p ⟶ₕ Y' p}
    (hf : a.Spec b p f f') (hg : a.Spec b p g g')
    (U : X.Sub) (V : Y.Sub) {r : G.R} (hr : 0 ≤ r) (hs : r ≤ G.res t.bar)
    (h : f'.image (a.red p U) ≤ g'.image (a.red p U) ⊔ (Y' p).rollIm r) :
    r * (f.image U).leak V ≤ a.refund b f U V p + r * (g.image U).leak V := by
  let D := (Y' p).rollIm r
  have k : f'.pass (a.red p U) (b.red p V) ≤ b.red p (g.pass U V) ⊔ D := by
    apply le_trans _ (sup_le_sup_right (hg.pass_le U V) D)
    exact sup_le (h.trans (sup_le_sup_right le_sup_left D)) (le_sup_right.trans le_sup_left)
  have low : r * (f.pass U V).dim ≤ a.refund b f U V p + r * (g.pass U V).dim := by
    have len (T) : r * T.dim = (b.red p T).leak D := by
      rw [show D = _ from rfl, (b.free_red hf.mem T).leak_rollIm (b.free hf.mem),
        max_eq_left hr,min_eq_left hs]
    rw [len,len,hf.refund_eq]
    apply le_trans (Sub.leak_triangle ..)
    apply add_le_add le_rfl
    apply le_trans (Sub.leak_mono_left k D)
    rw [Sub.leak_eq, Sub.leak_eq, sup_assoc, sup_idem]
  rw [Sub.leak_eq,Sub.leak_eq,mul_sub,mul_sub,← add_sub_assoc]
  exact sub_le_sub low le_rfl

end OAI.NumberTheory.RankCircuits.Collision
