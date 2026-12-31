module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Scaffold.Fork
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Crank
public import OAI.NumberTheory.Langlands.LatticeModifications.Turn

/-! Slope diagram across a turn. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

variable {v : List (Step n E)} {t l m b : ℕ} {σ : E ≃ E} {u : List (Step n E)}
    {X : Space k} [Finite E]
    {f : X ⟶ marked p k σ (u++v)} {g : X ⟶ marked p k σ (roll σ u v)}

variable (t l m b f g) in
structure Hinge where
  r : Ratchet p k v l m
  S : Scaffold t l f b
  T : Scaffold t m g b
  eq : f ≫ marked.rotate .. = g

namespace Hinge

open Langlands

variable (h : Hinge t l m b f g)

def turn : over t l f ⟶ over t m g :=
  turnOver h.r.room h.S.r h.S.bound h.eq

def move : h.S.Slope ⟶ h.T.Slope :=
  h.S.across h.T h.turn rfl

lemma cart : IsPullback h.turn (project ..) (project ..) (h.r.shift σ u) :=
  turnOver_cart _ _ _ _ h.T.r h.T.bound

lemma loft_cart :
    IsPullback h.move (pb.snd ..) (pb.snd ..) h.turn :=
  .of_right (by exact pb.isPullback (isoJet.lower h.S.level) (tagKey _ l f)) rfl (pb.isPullback ..)

variable (f) in
def ear : X ⟶ chain p k v := f ≫ marked.forget .. ≫ chain.right ..

include h in
omit [Finite E] in
lemma ear_src : ear f ≫ chain.src .. = finish g := by
  unfold finish
  rw [← h.eq]
  rfl

def cross : h.T.Slope ⟶ h.r.high.gd.arr :=
  pb.lift (h.S.crossFork h.T) (h.T.label ≫ ear f) <|
    Space.hom_ext fun _ _ => isoJet.src_shift ..

lemma move_cross :
    (h.move ≫ h.cross) ≫ h.r.high.map.arr = h.S.fork :=
  h.S.across_crossFork (i := h.turn) h.T rfl rfl

lemma cross_click :
    (h.cross ≫ h.r.click) ≫ h.r.low.map.arr = h.T.fork := by
  refine Space.hom_ext fun _ y => ?_
  change isoJet.shift _ (isoJet.shift _ (h.T.wire.app y) _ _) (((h.T.label ≫ ear f) ≫
    chain.src ..).app y) _ = isoJet.shift ..
  refine ZariskiSep.eq_of_locEq ((isoJet.locally_gauge (h.T.wire.app y)).mono ?_)
  rintro B φ ⟨_,_,x⟩
  simp only [isoJet.map_shift, ← x, isoJet.shift_ofGauge,Category.assoc,h.ear_src]

open isoJet hiding comp_app
variable {A : CommAlgCat.{0} k}

private lemma high_tgt_aux (y : h.S.Slope A)
    (c x : ghostGauge p k n E A)
    (i : y.val.1 = ofGauge b (latSpace.std p n E A) x⁻¹)
    (j : (clasp ..).app y.val.2 = ofGauge l ((isoJet.src ..).app ((clasp ..).app y.val.2)) c) :
    h.r.high.gd.tgt.app ((h.move ≫ h.cross).app y) =
      ((project ..).app y.val.2).path.right := by
  let d := y.val.2.val.1
  have ee : d.val.2.1 = f.app (h.S.label.app y) := y.val.2.property
  have w := witness h.S.r d.property
    (by rw [ee]; exact h.S.bound _) (x := x) (b := c)
    ⟨j, y.property.symm.trans (by rw [i,lower_ofGauge])⟩
  have q : (ear f).app (h.S.label.app y) = (chain.ghostAc ..).act (fx σ x)
      (((project ..).app y.val.2).path.right) :=
    congrArg (fun z => z.right)
      ((congrArg Subtype.val ee.symm).trans w.path)
  have fk : h.S.fork.app y = ofGauge l ((h.S.label ≫ finish f).app y) (fx σ x)⁻¹ := by
    change shift _ ((F ..).app y.val.1) _ _ = _
    simp only [i,F_ofGauge,(ghostGauge.isHom_F ..).inv,shift_ofGauge]
  change transport (((h.move ≫ h.cross) ≫ h.r.high.map.arr).app y) ((ear f).app (h.S.label.app y)) _ = _
  simp only [h.move_cross,q,fk,transport_ofGauge]
  erw [← Gr.Ac.mul_act, inv_mul_cancel, Gr.Ac.one_act]

private lemma high_tgt (y : h.S.Slope A) :
    h.r.high.gd.tgt.app ((h.move ≫ h.cross).app y) =
      h.r.high.gd.tgt.app ((h.r.peg σ u).app ((project ..).app y.val.2)) := by
  rw [← comp_app (h.r.peg σ u),h.r.peg_tgt]
  have s : (isoJet.src ..).app y.val.1 = latSpace.std p n E A :=
    (src_lower_app y.val.1 h.S.level).symm.trans
      ((congrArg _ y.property).trans (fitOver h.S.r h.S.bound _).std)
  refine ZariskiSep.eq_of_locEq (((locally_gauge_src _ _ s).and
    (locally_gauge_src _ ((clasp ..).app y.val.2) rfl)).mono ?_)
  rintro B φ ⟨⟨x,i⟩,⟨c,j⟩⟩
  simp only [← Hom.naturality]
  refine h.high_tgt_aux _ c x⁻¹ ?_ ?_
  · rw [latSpace.map_std] at i
    rw [inv_inv]
    exact i.symm
  · change (clasp ..).app ((over ..).map φ _) = _
    simp only [← Hom.naturality] at j
    exact j.symm
def baseHi := pb.snd (isoJet.lower h.S.level) (tagKey t l f) ≫ project .. ≫ h.r.peg σ u
def baseLo := pb.snd (isoJet.lower h.T.level) (tagKey t m g) ≫ project .. ≫ h.r.post σ u

lemma cross_tgt : (h.move ≫ h.cross) ≫ h.r.high.gd.tgt = h.baseHi ≫ h.r.high.gd.tgt :=
  Space.hom_ext fun _ y => h.high_tgt y

lemma move_base : h.move ≫ h.baseLo = h.baseHi ≫ h.r.click := by
  unfold baseHi baseLo
  rw [Category.assoc,Category.assoc,Category.assoc,h.r.peg_click]
  rfl

variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
    [JetAcyclic p k n E]

lemma square : IsPullback h.baseHi h.move h.r.click h.baseLo :=
  h.loft_cart.flip.paste_horiz (h.cart.flip.paste_horiz (h.r.square σ u))

lemma move_surj : ZarSurj h.move := by
  intro A x
  refine (h.r.surj (h.baseLo.app x)).mono ?_
  rintro B φ ⟨y,e⟩
  obtain ⟨z,-,a⟩ := h.square.exists_app y _ (e.trans (h.baseLo.naturality φ x).symm)
  exact ⟨z,a⟩

lemma cross_tgt_lo :
    (h.cross ≫ h.r.click) ≫ h.r.low.gd.tgt = h.baseLo ≫ h.r.low.gd.tgt := by
  have r : h.r.click ≫ h.r.low.gd.tgt = h.r.high.gd.tgt :=
    Space.hom_ext fun _ x => Ratchet.tgt_click _
  apply h.move_surj.hom_ext
  rw [Category.assoc,r,← Category.assoc h.move h.baseLo,h.move_base,Category.assoc,r,← Category.assoc]
  exact h.cross_tgt

end OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Hinge
