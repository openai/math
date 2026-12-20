/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Coupon
public import OAI.NumberTheory.RankCircuits.SQ.VerBill

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

open Square.Curve Bundle
open scoped Square.CastFees

namespace Pas.Board.Covers

variable {G σ : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} [C.Compact] [W.Graded]
variable {V : C.Obj} {V' : HPrime → H.Obj}
variable {S : NSA.Obj.{0}} [HIdx S] {b : Board S V} {ok} (h : b.Covers ok) (p : Bit S)
variable {a : W.Bundle V V'}
variable (r : ∀ i j, a.Budget σ a (b.leg p i j) 0)
include r

lemma relay_budget :
    (a ×ᵥ a).Budget σ (a ×ᵥ a) (h.relay p).hom 0 := by
  rw [h.relay_hom,Board.remix]
  simpa only [add_zero] using
    ((r false false).copair (r true false)).pair ((r false true).copair (r true true))

lemma relay_half {F : (V ×ₕ V).Flag} (w : F.box 2) :
    (a ×ᵥ a).dg F ≤ₐ[G.res σ.v] (a ×ᵥ a).dg ((h.relay p).move F) := by
  have l := (a ×ᵥ a).dg_move (a ×ᵥ a) (h.relay p) w (by norm_num)
  rtrop only [l,h.relay_budget p r]

lemma dg_send {F : V.Flag} (w : F.box 2) :
    (a ×ᵥ a).dg (h.send p F) =ₐ[G.res σ.v] 2*a.dg F := by
  have l := h.relay_half p r (w.prod w)
  have u := h.relay_half p r (h.send_box p w)
  change _ ≤ₐ[_] (a ×ᵥ a).dg (h.send p F) at l
  rw [show (h.relay p).move (h.send p F) = F.prod F from h.return_send p F] at u
  have fit := w.fits (g:=t.h) (by trop)
  rtrop only [l,u,a.dg_prod a fit fit,(r false false).1]

end Pas.Board.Covers

namespace Ink

variable [PlaceAPI]
variable {z : Archive} {s : Slot}
variable (p : Bit z.Spect)

omit [PlaceAPI] in
lemma Test.ver {f} (t : Test z s false f)
    (l : z.main.Live s) {A} (c : z.main.Cheap A) :
    f.comp (z.main.ver s A) = (z.main.ver s A).comp f := by
  rcases t with rfl|⟨q,i,m,_,rfl⟩
  · simp
  · have d : z.main.Cheap (z.main.powMat q i) := by trop
    exact (z.main.ver_scalar_comm l d c).symm

omit [PlaceAPI] in
lemma price_leg (i j) : z.main.price (z.hawser.map (p.leg i j)) = 0 := by
  have h := z.hawser.price (p.leg i j)
  rw [p.ht_leg, zero_div] at h
  trop

lemma raw_leg (r : s.Mod z.main.u) (i j) :
    (z.fixture.bank s).Budget z.main.u (z.fixture.bank s) ((z.helm s).leg p i j) 0 := by
  have b := z.main.slot_ver_price r z.main.u.mod_zero z.fixture.worn_base
    (A:=z.hawser.map (p.leg i j)) (by rw [price_leg]; trop)
  rwa [price_leg,mul_zero,zero_mul] at b

lemma fixed_leg (r : s.Mod z.main.u) (i j) :
    (z.torque.body s 0).Budget z.main.u (z.torque.body s 0) ((z.helm s).leg p i j) 0 := by
  have b := z.torque.slot_ver_price r z.main.u.mod_zero z.torque.ready_coat
    (A:=z.hawser.map (p.leg i j)) (by rw [price_leg]; trop)
  rwa [price_leg,mul_zero,zero_mul] at b

omit [PlaceAPI]

lemma Test.send {f} (t : Test z s false f) (l : z.main.Live s) {F : (z.main.X s).Flag}
    (e : F.leak f F = 0) :
    ((z.wire l).send p F).leak (f.prod f) ((z.wire l).send p F) = 0 := by
  have c : (f.prod f).comp ((z.wire l).relay p).hom =
      ((z.wire l).relay p).hom.comp (f.prod f) := by
    have comm (i j) : f.comp ((z.helm s).leg p i j) = ((z.helm s).leg p i j).comp f :=
      t.ver l (A := z.hawser.map (p.leg i j)) (by trop [price_leg p i j])
    apply Hom.ext
    intro w
    simp [Board.Covers.relay_hom,Board.remix_apply]
    simp only [← Hom.comp_apply,comm,and_self]
  rw [(z.wire l).send_def, Flag.leak_move_square (f.prod f) (f.prod f) _ _ _ c]
  apply le_antisymm _ (Flag.leak_nonneg ..)
  exact (Flag.leak_prod_le ..).trans_eq (by rw [e,zero_add])
