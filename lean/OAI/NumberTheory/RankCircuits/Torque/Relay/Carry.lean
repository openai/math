/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Feed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}

namespace HX.Obj.Flag

variable (X : V.Flag) (Y : W.Flag) (Z : U.Flag)

lemma leak_pair (f : V ⟶ₕ W) (g : V ⟶ₕ U) :
    X.leak (f.pair g) (Y.prod Z) ≤ X.leak f Y + X.leak g Z := by
  layer t
  rw [cut_prod, ←Sub.leak_prod]
  apply Sub.leak_mono_left
  rw [Hom.image_le_iff]
  intro w hw
  simp [Hom.mem_image]
  exact ⟨⟨_,hw,rfl⟩, ⟨_,hw,rfl⟩⟩

lemma leak_copair (f : V ⟶ₕ U) (g : W ⟶ₕ U) :
    (X.prod Y).leak (f.copair g) Z ≤ X.leak f Z + Y.leak g Z := by
  layer t
  rw [cut_prod]
  refine le_trans ?_ (Sub.leak_sup_le _ _ _ _)
  rw [sup_idem]
  apply Sub.leak_mono_left
  rw [Hom.image_le_iff]
  intro w hw
  rw [Sub.mem_prod] at hw
  rw [Hom.copair_apply,Sub.mem_sup]
  exact ⟨_, Hom.mem_image.mpr ⟨_,hw.1,rfl⟩, _, Hom.mem_image.mpr ⟨_,hw.2,rfl⟩, rfl⟩

def dbl (X : V.Flag) := X.prod X

lemma dbl_prod (X : V.Flag) : X.dbl = X.prod X := rfl

end HX.Obj.Flag

namespace Pas.Board.Covers

variable {S : NSA.Obj.{0}} [HIdx S] {b : Board S V} {ok}
  (h : b.Covers ok) (p : Bit S)

def send (X : V.Flag) := h.relay p • X.dbl

lemma return_send (X : V.Flag) : h.relay p • h.send p X = X.dbl :=
  h.return_relay ..

lemma relay_le {X Y : Bool → V.Flag}
    (e : ∀ i j t, (b.leg p i j).image ((X i).cut t) ≤ (Y j).cut t) (t) :
    (h.relay p • (X false).prod (X true)).cut t ≤ ((Y false).prod (Y true)).cut t := by
  change ((h.relay p).move _).cut _ ≤ _
  rw [Iso.cut_move,Flag.cut_prod,Flag.cut_prod,Hom.image_le_iff]
  intro w hw
  rw [Sub.mem_prod] at hw
  simp only [h.relay_hom,remix_apply,Sub.mem_prod, El.fst_pair,El.snd_pair]
  constructor <;> exact Sub.add_mem _ (Hom.image_le_iff.mp (e _ _ t) hw.1) (Hom.image_le_iff.mp (e _ _ t) hw.2)

lemma send_eq (X : V.Flag) (Y : Bool → V.Flag)
    (e : ∀ i j t, (b.leg p i j).image (X.cut t) ≤ (Y j).cut t)
    (f : ∀ i j t, (b.leg p i j).image ((Y i).cut t) ≤ X.cut t) :
    h.send p X = (Y false).prod (Y true) := by
  apply HX.Obj.Flag.ext
  intro t
  apply le_antisymm (h.relay_le p (X := fun _ => X) e t)
  rw [← h.return_relay p ((Y false).prod (Y true))]
  change ((h.relay p).move _).cut _ ≤ ((h.relay p).move _).cut _
  rw [Iso.cut_move,Iso.cut_move]
  exact Hom.image_mono _ (h.relay_le p (Y := fun _ => X) f t)

lemma relay_over (X Y : Bool → V.Flag) {r : G.R}
    (e : ∀ i j, (X i).leak (b.leg p i j) (Y j) ≤ r) :
    (h.relay p • (X false).prod (X true)).over ((Y false).prod (Y true)) ≤ 4*r := by
  change ((h.relay p).move _).over _ ≤ _
  rw [← Iso.leak_eq_over,h.relay_hom, remix]
  refine (Flag.leak_pair ..).trans ?_
  have l j := ((X false).leak_copair (X true) (Y j) ..).trans
    (add_le_add (e false j) (e true j))
  exact (add_le_add (l false) (l true)).trans_eq (by ring)
