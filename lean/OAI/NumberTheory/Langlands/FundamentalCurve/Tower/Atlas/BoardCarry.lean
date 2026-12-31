module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mixed
public import OAI.NumberTheory.Langlands.FundamentalCurve.FactorLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.ArrowPP
public import OAI.NumberTheory.Langlands.TensorPP.Triple

import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcStrip
import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRule
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcLattice
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Switches preserve mixed jets

First use the relay on the full mixed jet: `ArcStrip` supplies
the spectator stripping identity (ease of splitting on the active-axis
inputs here). Then restrict to each slot, using the rectangle result
for denominators. For the whole board we argue again by restriction, to
each sector of the slot.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas

open Slot Level.IsTape

open ArithmeticIntersections Arith
open scoped Ac

attribute [local implicit_reducible] NNReal.toReal

variable [AJHorizontal]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {L : T.Level} (A : T.Atlas) [A.Valid]
    {X Y E : B.R.N} {w u : NNReal}
    {a b f g H : Profile L.K} {x : (T.prod Bool).pred X}

section

variable (E g)

/-- Full-board slot with spectator. -/
private noncomputable def loaded (f : Profile L.K) (x : (T.prod Bool).pred X) :=
  L.unary.ten.cyl12 E (A.slot L g.tightWidth f x)

private lemma load (hf : f ≤ g) (hx : (Stage L).mem x) :
    A.loaded E g f x = A.loaded E g g x ⊔
      L.unary.ten.lcyl X (L.unary.ten.cyl E ((A.proj_isTape L).kernel g.tightWidth f)) := by
  rw [L.unary.ten.lcyl_cyl_eq,loaded,← A.restrict_slot hf le_rfl hx,
    TensorPP.cyl12,L.unary.ten.cyl_sup,L.unary.map_sup]
  rfl

private lemma loaded_le (hf : a ≤ f) (hg : f ≤ g) (hx : (Stage L).mem x) :
    A.loaded E g f x ≤ A.loaded E g a x := by
  rw [loaded,loaded,← A.restrict_slot (w := g.tightWidth) hf (Profile.mass_le_mass hg) hx]
  exact L.unary.map_mono _ (L.unary.ten.cyl_mono _ le_sup_left)

private lemma loaded_sup (ha : a ≤ g) (hb : b ≤ g) (hx : (Stage L).mem x) :
    A.loaded E g (a ⊔ b) x = A.loaded E g a x ⊓ A.loaded E g b x := by
  have s : A.slot L g.tightWidth (a ⊔ b) x =
      A.slot L g.tightWidth a x ⊓ A.slot L g.tightWidth b x := by
    have fit : g.mass ≤ g.tightWidth := le_rfl
    apply (L.lane false).injective
    rw [(L.lane false).app_inf,A.lane_slot (Profile.mass_le_mass (sup_le ha hb)) hx,
      A.lane_slot (Profile.mass_le_mass ha) hx,A.lane_slot (Profile.mass_le_mass hb) hx]
    exact (A.pairLaws.shows (fits_pull fit)).wCut_sup (early ha) (early hb) x
  rw [loaded,s,TensorPP.cyl12,L.unary.ten.cyl_inf,L.unary.map_hom_inf]
  rfl

private lemma loaded_glue (hf : f ≤ g) (hx : (Stage L).mem x)
    {χ : L.CompactPt} (d : Fan χ L.K) {u}
    (h : ∀ i, u ≤ A.loaded E g (d.part i f) x) :
    u ≤ A.loaded E g f x := by
  have p i := (d.le i f).trans hf
  rw [← d.sup f]
  generalize (Finset.univ : Finset (Fin d.n)) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact (h d.root).trans (A.loaded_le _ _ bot_le (p _) hx)
  | @insert i s _ ih =>
    rw [Finset.sup_insert,A.loaded_sup E g (p i) (Finset.sup_le (fun j _ => p j)) hx]
    exact le_inf (h i) ih

private lemma mixed_load (hb : b ≤ g) (ha : a ≤ g) (hx : (Stage L).mem x) :
    L.unary.ten.cyl12 E (A.mixed L g.tightWidth a b x) =
      A.loaded E g b x ⊓ A.loaded E g a ⊥ := by
  have m : a.mass ≤ g.tightWidth := Profile.mass_le_mass ha
  have e : A.slot L g.tightWidth a (X := X) ⊥ = A.wallK L g.tightWidth a X := by
    apply (L.lane false).injective
    rw [A.lane_slot m (Stage L).toClosed.bot,A.lane_wall]
    exact (A.ready_pair m).wCut_bot
  rw [A.mixed_eq _ (Profile.mass_le_mass hb) hx, ← e,
    TensorPP.cyl12,L.unary.ten.cyl_inf,L.unary.map_hom_inf]
  rfl
end

variable {χ : L.CompactPt} [WindowCore] [HaveCompactArc]

private lemma preserves (k : Switch (A.proj_isTape L) χ E)
    (g : Profile L.K) (hx : (Stage L).mem x) :
    L.unary.image (flank L.unary.ten X (k.op g)) (A.loaded E g g x) ≤ A.loaded E g g x := by
  have fit : g.mass ≤ g.tightWidth := le_rfl
  have hs : Split (T.prod Bool).toRawPP k.β (L.lane true k.K) := by
    constructor
    · rw [← (L.lane true).app_pre,k.split.ker,(L.lane true).app_bot]
    · rw [← (L.lane true).app_top (X := E),
        ← (L.lane true).app_map,← (L.lane true).app_sup,k.split.fills,(L.lane true).app_top]
  let y := A.slot L g.tightWidth g x
  have hr : L.unary.map (X ◁ₐ aid _) y ≤ y := by rw [tMap_aid,L.unary.map_aid]
  refine spectator_rule L.unary k.compl hr ?_
  refine (L.unary.pre_mono _ (sup_le_sup le_rfl (L.unary.ten.rect_le_cyl ..))).trans ?_
  rw [← (L.lane false).app_le_app,(L.lane false).app_pre,(L.lane false).app_sup,
    (L.lane false).app_pre, WireSys.Emb.app_lcyl, backside,(L.lane false).app_map,
    (L.lane false).app_cyl, (L.lane false).app_cyl,
    A.lane_slot fit hx, A.active fit]
  refine le_of_eq ((A.ready_pair fit).toPacket.strip hs ?_ x)
  have h := congrArg (L.lane false).app (k.full_split g).ker
  rw [(L.lane false).app_pre,(L.lane false).app_bot,backside,
    (L.lane false).app_map,A.active fit] at h
  exact h

private lemma sends (k : Switch (A.proj_isTape L) χ E)
    (hf : k.target + f ≤ g) (hx : (Stage L).mem x) :
    L.unary.image (flank L.unary.ten X (k.op g)) (A.loaded E g f x) ≤
      A.loaded E g (k.target + f) x := by
  have l : f ≤ g := le_add_self.trans hf
  rw [A.load E g l hx,A.load E g hf hx,
    image_sup (arrow_flank _ _ (k.arrow g)).1,image_flank]
  exact sup_le_sup (A.preserves k g hx) (L.unary.ten.lcyl_mono X (k.carries hf))

variable {δ : ℝ}

private lemma action (D : Switchboard (A.proj_isTape L) χ H δ)
    (hf : D.F + f ≤ g) (hx : (Stage L).mem x) :
    L.unary.image (flank L.unary.ten X (D.op g)) (A.loaded D.E g f x) ≤
      A.loaded D.E g (D.F + f) x := by
  refine A.loaded_glue D.E g hf hx D.toFan ?_
  intro i
  have h : (D.sw i).target + f ≤ g := by
    rw [D.target_eq]
    exact (add_le_add (D.toFan.le i D.F) le_rfl).trans hf
  refine (image_le (flank_le _ _ (D.op_le g i)) _).trans (sup_le ?_ ?_)
  · refine (A.sends (D.sw i) h hx).trans (A.loaded_le D.E g ?_ h hx)
    rw [D.target_eq]
    exact D.le_add i D.F f
  · apply le_trans _ (A.loaded_le D.E g (D.mono i hf) (D.toFan.le i g) hx)
    rw [A.load _ _ (D.toFan.le i g) hx]
    exact le_sup_right

public lemma mixed_action (D : Switchboard (A.proj_isTape L) χ H δ)
    (h : a ≤ b) (hb : D.F + b ≤ g) (hx : (Stage L).mem x) :
    L.unary.image (flank L.unary.ten X (D.op g))
      (L.unary.ten.cyl12 D.E (A.mixed L g.tightWidth a b x)) ≤
      L.unary.ten.cyl12 D.E (A.mixed L g.tightWidth (D.F+a) (D.F+b) x) := by
  have ha : D.F + a ≤ g := (add_le_add le_rfl h).trans hb
  have l : b ≤ g := le_add_self.trans hb
  rw [A.mixed_load _ _ l (h.trans l) hx, A.mixed_load _ _ hb ha hx]
  exact le_inf ((image_mono _ _ inf_le_left).trans (A.action D hb hx))
    ((image_mono _ _ inf_le_right).trans (A.action D ha (Stage L).toClosed.bot))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas
