module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Leaf
public import OAI.NumberTheory.Langlands.BlochKato.Square.Restriction
public import OAI.NumberTheory.Langlands.BlochKato.Square.SeamTiles
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomMap

/-!
# Acting on seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [Bench A]
variable {P' R' : Post G ι}
variable [Zoom] [ZoomGeometry]
variable {X Y Z : Cut (zoom S 2)}

abbrev std (x : Cut S) := x.map (zStd 2)

def flap (A : Slots G ι S) (P Q : Post G ι) (X Y : Cut (zoom S 2)) :=
  (delta A P Q).hi ⊓ (zBox A P).corect (zBox A Q) X Y

theorem delta_sub : (delta A P Q).IsSub (zBox A P ⊗ᵥ zBox A Q) :=
  Ivl.isSub_sub ..

theorem has_flap (hx : (zBox A P).Has X) (hy : (zBox A Q).Has Y) :
    (delta A P Q).Has (flap A P Q X Y) :=
  ⟨le_inf (delta A P Q).le (hx.corect hy).1, inf_le_left⟩

structure Row (Q : Post G ι) (A : Slots G ι S) (P R : Post G ι) (a : Cut S) : Prop
    extends Epic A P R a where
  source : Apart P Q
  target : Apart R Q
  fresh : Apart a Q

theorem Row.seq (h : Row Q A P R a) (k : Row Q A R R' b) :
    Row Q A P R' (a ≫ₖ b) :=
  ⟨h.toEpic.seq k.toEpic,h.source,k.target,(h.fresh.symm.seqK k.fresh.symm).symm⟩


variable {α : Type*} [MulAction Sym α] {x : α}

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Apart.std (d : Apart x a) : Apart x (std a) :=
  Cut.apart_zStd.mpr d

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Apart.zb (d : Apart x P) : Apart x (zBox A P) :=
  Ivl.apart_zStd.mpr (d.boxP bs)

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Apart.panel (d : Apart x P) (i U V) :
    Apart x (P.panel A i U V) := by
  rw [P.panel_eq bs]
  exact (d.slotP bs ..).infK (d.slotP bs ..)

theorem Epic.std_epic (h : Epic A P R a) : (std a).Epic (zBox A P) (zBox A R) :=
  ⟨h.hom.map _,by unfold std; rw [← Cut.map_ran,h.ran]; rfl⟩

namespace Row

theorem band_image (h : Row Q A P R a) (j) :
    ((P.box A).wk (R.box A) a (Q.box A)).image (band A P Q j) ≤ band A R Q j := by
  have b := Q.bare_box A
  have u := h.hom.wk b ((h.source.symm.boxP bs).symm.boxP bs).symm
    ((h.target.symm.boxP bs).symm.boxP bs).symm (h.fresh.boxP bs).symm
  have v := has_band (A:=A) bs h.target j
  apply (u.image_le_iff (has_band bs h.source j) v).mpr
  apply band_le_of bs h.source j (u.rel.rev.has_image _).1
  intro e f s s' t t' h₁ h₂
  have d {α : Type} [MulAction Sym α] {x : α} (g : Apart x Q) :
      Apart (Q.box A, Q.testPanel A e f t t') x :=
    ((g.boxP bs).prod (g.panel ..)).symm
  rw [← u.image_le_iff ((P.has_panel bs ..).rect (Q.has_panel bs ..)) v,
    h.hom.image_rect (P.has_panel bs ..) (Q.has_panel bs ..) b
      ((d h.source).boxP bs) ((d h.target).boxP bs) (d h.fresh) ((d h.source).panel ..)]
  exact le_trans (Ivl.rect_mono _ _ (h.toArrow.panel bs ..) le_rfl)
    (rect_le_band bs h.target j e f h₁ h₂)

theorem full (h : Row Q A P R a) :
    ((zBox A P).wk (zBox A R) (std a) (zBox A Q)).Epic
      (zBox A P ⊗ᵥ zBox A Q) (zBox A R ⊗ᵥ zBox A Q) :=
  epic_wk h.toEpic.std_epic (bare_zBox ..) h.source.zb.symm.zb
    h.target.zb.symm.zb h.fresh.zb.symm.std

theorem act (h : Row Q A P R a) :
    (deltaAct A P Q R a).Hom (delta A P Q) (delta A R Q) := by
  apply hom_restrict h.full.hom delta_sub delta_sub
  exact (((zRep_zBox A P).wk (zRep_zBox A R) (Cut.ZRep.std 2 a) (zRep_zBox A Q)).image
    (zRep_hi_delta bs h.source)).le (zRep_hi_delta bs h.target)
    (Filter.Eventually.of_forall h.band_image)

theorem pre_flap (h : Row Q A P R a)
    (hx : (zBox A R).Has X) (hy : (zBox A Q).Has Y)
    (i : Apart P Y) (j : Apart R Y) (r : Apart a Y) (d : Apart X Q) :
    (deltaAct A P Q R a).rev.image (flap A R Q X Y) =
      flap A P Q ((std a).rev.image X) Y := by
  unfold flap
  exact (pre_restrict h.full.hom delta_sub delta_sub h.act (hx.corect hy)).trans
    (congrArg _ (pre_corect h.toEpic.std_epic hx hy (bare_zBox ..)
      (h.source.zb.prod i).symm.zb (h.target.zb.prod j).symm.zb
      (h.fresh.zb.prod r).symm.std d.zb.symm))

theorem act_seq (h : Row Q A P R a) (k : Row Q A R R' b) :
    deltaAct A P Q R' (a ≫ₖ b) = deltaAct A P Q R a ≫ₖ deltaAct A R Q R' b := by
  have s := Cut.Rel.wk_seq h.toEpic.std_epic.rel k.toEpic.std_epic.rel
    (bare_zBox A Q) h.source.zb.symm.zb h.target.zb.symm.zb k.target.zb.symm.zb
    h.fresh.zb.symm.std k.fresh.zb.symm.std
  have t := h.act.rel.seq_ident
  unfold deltaAct at t ⊢
  rw [← Cut.seq_assoc _ (delta A R Q).ident, t]
  unfold Ivl.ampRel
  rw [Cut.map_seq,s,Cut.seq_assoc]

end Row


theorem act_ident : deltaAct A P Q P (P.box A).ident = (delta A P Q).ident := by
  unfold deltaAct Ivl.ampRel
  rw [Cut.map_ident,Ivl.wk_ident _ (bare_zBox ..)]
  exact delta_sub.within.seq_ident

theorem Row.iso (h : Row Q A P R a) (u : Twin A P R a) :
    (deltaAct A P Q R a).Iso (delta A P Q) (delta A R Q) := by
  have k : Row Q A R P a.rev := ⟨u.rev.epic,h.target,h.source,h.fresh.symm.revK.symm⟩
  exact h.act.rel.iso_of_inverse ((h.act_seq k).symm.trans (by rw [u.iso.seq_rev,act_ident]))
    ((k.act_seq h).symm.trans (by rw [u.iso.rev_seq_self,act_ident]))

theorem flap_comm (X Y) :
    flap A P Q X Y = flap A Q P Y X := by
  unfold flap; rw [Ivl.corect_comm,delta_comm]

theorem deltaSlot_flap (i U) :
    deltaSlot A P Q i U = flap A P Q (std (P.slot A i U)) (zBox A Q).lo := by
  rw [flap,Ivl.corect_lo_right ((P.has_slot bs i U).map _)]
  rfl

theorem flap_has_deltaSlot (i U) : (delta A P Q).Has (deltaSlot A P Q i U) := by
  rw [deltaSlot_flap]; exact has_flap ((P.has_slot bs i U).map _) (Ivl.has_lo _)

theorem std_pre (a x : Cut S) : (std a).rev.image (std x) = std (a.rev.image x) := by
  unfold std; rw [Cut.map_image,Cut.map_rev]

theorem Row.slot_image (h : Row Q A P R a) (u : Twin A P R a) (i U) :
    (deltaAct A P Q R a).image (deltaSlot A P Q i U) = deltaSlot A R Q i U := by
  have e : (deltaAct A P Q R a).rev.image (deltaSlot A R Q i U) = deltaSlot A P Q i U := by
    rw [deltaSlot_flap,deltaSlot_flap,h.pre_flap ((R.has_slot bs ..).map _) (Ivl.has_lo _)
      h.source.zb.loK h.target.zb.loK h.fresh.zb.loK
      (h.target.symm.slotP bs ..).std.symm,std_pre,u.rev.slot_eq bs]
  rw [← e,(h.iso u).image_rev_image (flap_has_deltaSlot ..)]

end OAI.NumberTheory.Langlands.BlochKato.Square
