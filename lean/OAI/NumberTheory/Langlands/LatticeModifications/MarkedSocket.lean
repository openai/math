module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bearing
public import OAI.NumberTheory.Langlands.LatticeModifications.Quill
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen

/-! The hut coordinates at a bearing. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l u : ℕ} {A B : CommAlgCat.{0} k}
  {f : X ⟶ marked p k σ w} {y : pt k ⟶ X}
  (r : MarkRange w a t l) (hf : marked.MapsBounded f a)

namespace Bearing

variable {d : pt k ⟶ stand t l f y} (b : Bearing d)


def startJet : pt k ⟶ isoJet p k n E l where
  app _ := ofGauge _ (latSpace.std p n E _) (b.g _)
  naturality φ _ := by rw [map_ofGauge, latSpace.map_std,map_g]

def pen : isoBundle.Pen l (latSpace.stdHom p k n E) (y ≫ finish f) where
  a := latSpace.stdHom .. ≫ refl ..
  b := startJet b
  a_src := by simp
  a_tgt := by simp; rfl
  b_src := Space.hom_ext fun _ _ => src_ofGauge ..
  b_tgt := Space.hom_ext fun _ _ => (tgt_ofGauge ..).trans b.endpoint


omit [Finite E] in
lemma swing_perfect [PerfectRing A p] (h : teich p k n E l A) :
    swing.app h =
      ghostGauge.pt (Gauge.map (algebraMap _ _) (teich.emitGauge h)) := by
  simp only [swing,Space.comp_app,ghostGauge.ofJet_pt]
  refine congrArg ghostGauge.pt (funext fun i => Units.ext (Matrix.ext fun r s => ?_))
  exact Ghost.ofJet_of _

lemma bead (h : teich p k n E l A) :
    (teich.bead ..).app h =
      ofGauge _ (latSpace.std p n E A) (swing.app h) := by
  let m : teich p k n E l ⟶ isoJet p k n E l :=
    ⟨fun x => ofGauge _ (latSpace.std p n E _) (swing.app x), fun φ _ => by rw [map_ofGauge,latSpace.map_std,← Hom.naturality]⟩
  have e : teich.bead .. = m := by
    apply PerfectLocal.hom_ext p
    intro B _ x
    dsimp only [m]
    rw [teich.bead_app,swing_perfect, ← Lats.pt_std,ofGauge_pt]
  rw [e]

lemma quill_app (h : teich p k n E l A) :
    b.pen.quill.app h = ofGauge _ (latSpace.std p n E A) (b.run h) := by
  change follow (follow ((isoJet.refl _ _ _ _ l).app (latSpace.std p n E A))
    ((teich.bead ..).app h) _) (ofGauge _ (latSpace.std p n E A) (b.g A)) _ = _
  simp only [bead, ← ofGauge_one,follow_ofGauge,mul_one]
  rfl


variable (d) in
abbrev dive : teich p k n E l ⟶ over t l f :=
  landmark r hf d ≫ pb.fst ..

@[reassoc] lemma dive_portal :
    dive r hf d ≫ portal .. = toPt _ ≫ prod.lift y (latSpace.stdHom ..) := by
  rw [dive,Category.assoc,(pb.isPullback ..).w,← Category.assoc]
  rfl

lemma dive_key (h : teich p k n E l A) :
    (dive r hf d ≫ tagKey ..).app h =
      ofGauge _ (latSpace.std p n E A) (b.run h)⁻¹ :=
  Witness.key (b.at_turn r hf h)

variable [JetDigitIso p k n E]

def socket : teich p k n E l ⟶ hut l f :=
  (isoBundle.isPullback ..).lift b.pen.quill (toPt _ ≫ prod.lift y (latSpace.stdHom ..))
    b.pen.quill_pb.w

@[reassoc] lemma socket_jet : b.socket ≫ isoBundle.jet .. = b.pen.quill :=
  (isoBundle.isPullback ..).lift_fst ..

lemma socket_pb :
    IsPullback b.socket (toPt _) (isoBundle.base ..) (prod.lift y (latSpace.stdHom ..)) :=
  .of_right (by rw [socket_jet]; exact b.pen.quill_pb)
    ((isoBundle.isPullback ..).lift_snd ..) (isoBundle.isPullback ..)


@[reassoc] lemma socket_sill :
    b.socket ≫ sill r hf = dive r hf d ≫ tagKey .. := by
  refine Space.hom_ext fun _ h => ?_
  rw [b.dive_key]
  change shift _ ((reverse ..).app ((b.socket ≫ isoBundle.jet ..).app h)) _ _ = _
  simp only [socket_jet,quill_app,reverse_ofGauge,shift_ofGauge]

variable [ChowBM k] [Biv (Space k)] [Orientation k] [JetOrientation p k n E]
    [JetOrientationLaws p k n E] [JetDigitLaw p k n E]

lemma socket_orient :
    (isoBundle.orient ..).base b.socket_pb = teich.orient .. := by
  simp only [isoBundle.orient,Op.base_base,socket_jet]
  exact b.pen.quill_orient

end Bearing
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
