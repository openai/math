/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Cable
public import OAI.NumberTheory.RankCircuits.Collision.RefoldHot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


private lemma image_id {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} (U : X.Sub) :
    (Hom.id X).image U = U := by ext; simp [Hom.mem_image]

open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)

variable {t : Slot} (e : Piece z.main s t)

abbrev parentGate (t) := A.gate.comp (z.main.resY t s r.p .canon)

include e in
lemma parent_surj : (A.parentGate t).Surjective :=
  A.epi.comp (z.main.resY_surj_canon e.live e.le (r.has z))

/-- Off-sector read, via hot restriction from superslot. -/
def broadcast : CutMap (z.main.X t) V :=
  (A.parent_surj e).cutMap.comp ((z.main.home t .canon).dye (r.has z))

lemma bcut (U) :
    A.broadcast e U = A.gate.image
      ((z.main.resY t s r.p .canon).image (z.main.paint t r.p .canon U)) := by
  rw [← Hom.image_comp]; rfl

lemma send (U) :
    A.broadcast e U ≤ A.read ((z.main.res t s).image U) := by
  rw [A.bcut,A.read_cut]
  exact A.gate.image_mono
    ((z.main.home_spec_res e.live e.le (r.has z) z.main.valid_canon).red_image U)

lemma return_cut (U) :
    A.read U ≤ A.broadcast e (e.inc.image U) := by
  rw [A.read_cut,A.bcut]
  apply A.gate.image_mono
  refine le_trans ?_ ((z.main.resY ..).image_mono ((e.inc_spec (r.has z)).red_image U))
  rw [← Hom.image_comp,e.undoY, image_id]; exact le_rfl



lemma broadcast_leak (U T) :
    (A.broadcast e U).leak (A.broadcast e T) ≤ z.main.G.res A.h * U.leak T := by
  have h (X) : A.broadcast e X =
      (A.drop.comp ((z.main.resY t s r.p .canon).bar (z.main.G.res A.h))).image
        (S.barInk t A.h X) := by
    rw [A.bcut,Hom.image_comp]
    change _ = A.drop.image
      (((z.main.resY ..).bar _).image ((r.into z.main t A.h).image _))
    rw [Grove.into,Hom.bar_image_toBar, ← A.drop_spec, Hom.image_comp]; rfl
  rw [h,h]
  exact (Hom.leak_image_le ..).trans ((S.ink_hom _ A.thick).leak ..)

lemma rim (U) (h : z.main.Stable t gR U) :
    gR.Tiny ((A.read ((z.main.res t s).image U)).leak (A.broadcast e U)) := by
  have d := (Sub.leak_mono_left (A.return_cut e ((z.main.res t s).image U)) _).trans
    (A.broadcast_leak e _ U)
  rw [← Hom.image_comp,e.inc_res] at d
  rtrop [A.thick,R.tangent,(h.split.slice_le s.a s.b).tiny,
    Sub.leak_nonneg (A.read ((z.main.res t s).image U)) (A.broadcast e U)]


lemma broadcast_plays {u : V.Aut} {X : (z.main.X t).Flag} {Y}
    (f : X.Fits gR) (h : ∀ x, z.main.Stable t gR (X.cut x))
    (p : R.zoom.Plays u (A.read.map (z.main.arcFlags t s X)) Y) :
    R.zoom.Plays u ((A.broadcast e).map X) Y := by
  rw [R.zoom.plays_iff,z.main.arcFlags_eq e.live e.le] at p
  rw [R.zoom.plays_iff]
  let j := A.read.comp (z.main.res_surj e.live e.le).cutMap
  have m := R.rad.2.2
  have v : Room gR V := by constructor <;> rtrop [A.mass,R.arc,R.tangent]
  have d : Dark gR ((A.broadcast e).map X) (j.map X) :=
    ⟨Hears.order (fun x => A.send e (X.cut x)),
     hears_of_cut (by trop) (f.map j) (f.map _) (by
       intro x
       rw [image_id]
       exact A.rim e _ (h x))⟩
  exact ((d.scale m).unison v ((f.map _).scale m) ((f.map j).scale m)).trans p


namespace Cable
variable {A} [SQ.Passage] {χ : Color} {u : V.Aut} {a : Stage.Reindex}
variable (w : A.Cable χ u a) {P : Phrase} (d : s.RadSub (P.q.slot ε))
include w

lemma radio_y :
    R.zoom.Plays u ((A.broadcast (R.piece d)).map (F.lamp _ y₀)) A.head :=
  A.broadcast_plays _ (F.fitLampR _ (ns_std _)) (fun x =>
    ((F.dawn_ret (ns_std _)).stable (by trop [R.rad.good P.q]) x).weaken (by trop))
    (w.listen_y d)

lemma radio_vote :
    R.zoom.Plays u ((A.broadcast (R.piece d)).map (F.ideal P.d P.q P.j ε χ)) (A.output P a) :=
  A.broadcast_plays _ (F.fitIdealR _ _ _ R.rad _) (F.wavy _ _ _ R.rad _).steady (w.listen_vote d)

end Cable
end Pickup
end OAI.NumberTheory.RankCircuits.Collision
