module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Stamp
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Filled
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Stencil arc lifts at broad widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open TimeGroup

@[simp] theorem pattern_red (w) (q) (x : (duo T).pred X) :
    r.pattern w (.red q x) = r.image w q x := rfl

@[simp] theorem pattern_join (w) (s t : Motif T X) :
    r.pattern w (s.join t) = r.pattern w s ⊔ r.pattern w t := rfl

@[simp] theorem pattern_meet (w) (s t : Motif T X) :
    r.pattern w (s.meet t) = r.pattern w s ⊓ r.pattern w t := rfl

variable {p q : Profile T.K} {w v : NNReal}

omit [B.R.NeutralTensor] in
theorem earlier_of (h : p ≤ q) : Arc.Earlier p q :=
  ⟨p.nonneg_apply, p.measurable, h⟩

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

theorem laws : A.DiagArcLaws r.y r.x := A.diagArcLaws r.ne

theorem ready (h : p.mass ≤ w) : r.arc.Ready (kappa T.K) w p := r.laws.ready h

theorem braid_den (w : NNReal) (p : Profile T.K) (X) :
    (duo T).map (tBraid ..).hom (r.arc.den w p X) = r.den w p X := by
  unfold Arc.den arc
  rw [r.laws.kernel]
  exact (duo T).ten.braid_lcyl ..

theorem den_le (h : q.mass ≤ w) (hp : p ≤ q) (X) :
    r.den w q X ≤ r.den w p X := by
  rw [← braid_den, ← braid_den]
  exact (duo T).map_mono _ ((r.ready h).den_le (earlier_of hp) X)

theorem image_bot (h : p.mass ≤ w) (X) : r.image w p (⊥ : (duo T).pred X) = r.den w p X := by
  rw [image, (r.ready h).wCut_bot, braid_den]

theorem image_top (h : p.mass ≤ w) (X) : r.image w p (⊤ : (duo T).pred X) = ⊤ := by
  rw [image, (r.ready h).wCut_top, (duo T).map_hom_top]

theorem den_le_image (h : p.mass ≤ w) (x : (duo T).pred X) :
    r.den w p X ≤ r.image w p x := by
  rw [← braid_den, image]
  exact (duo T).map_mono _ ((r.ready h).den_le_wCut x)

theorem den_le_pattern (h : p.mass ≤ w) {s : Motif T X} (hs : s.extent ≤ p) :
    r.den w p X ≤ r.pattern w s := by
  induction s with
  | red q x =>
    rw [pattern_red]
    exact (r.den_le h hs X).trans (r.den_le_image ((Profile.mass_le_mass hs).trans h) x)
  | join s t i _ => exact (i (le_sup_left.trans hs)).trans le_sup_left
  | meet s t i j => exact le_inf (i (le_sup_left.trans hs)) (j (le_sup_right.trans hs))

theorem transport (h : p.mass ≤ w) (hw : w ≤ v) (i) :
    r.arc.Transport (A.rad i w.prop v.prop) p := r.laws.transport h hw i

theorem rad_image (h : p.mass ≤ w) (hw : w ≤ v) (i) (x : (duo T).pred X) :
    (duo T).pre (A.rad i w.prop v.prop ▷ₐ X) (r.image v p x) = r.image w p x := by
  rw [image, image, (duo T).map_hom, (duo T).map_hom, ← (duo T).pre_seq]
  let f := A.rad i w.prop v.prop
  have e : f ▷ₐ X ≫ₐ (tBraid _ _).inv = (tBraid _ _).inv ≫ₐ X ◁ₐ f := by
    rw [← IsoA.hom_seq_eq_iff, ← Mor.seq_assoc, ← tBraid_nat, Mor.seq_assoc, IsoA.hom_inv,
      Mor.seq_aid]
  rw [e, (duo T).pre_seq, (r.transport h hw i).pre]

theorem rad_filled (h : p.mass ≤ w) (hw : w ≤ v) (i) (X : B.R.N) :
    Filled (duo T).toRankPP (A.rad i w.prop v.prop ▷ₐ X) (r.den v p X) := by
  have k := congrArg ((duo T).map (tBraid ..).hom) ((r.transport h hw i).fills X)
  rw [(duo T).map_sup, braid_den, ← (duo T).map_seq, tBraid_nat, (duo T).map_seq,
    (duo T).map_hom_top, (duo T).map_hom_top] at k
  exact k

theorem rad_den (h : p.mass ≤ w) (hw : w ≤ v) (i) (X : B.R.N) :
    (duo T).pre (A.rad i w.prop v.prop ▷ₐ X) (r.den v p X) = r.den w p X := by
  rw [← r.image_bot (h.trans hw), r.rad_image h hw, r.image_bot h]

theorem rad_pattern (h : p.mass ≤ w) (hw : w ≤ v) (i)
    {s : Motif T X} (hs : s.extent ≤ p) :
    (duo T).pre (A.rad i w.prop v.prop ▷ₐ X) (r.pattern v s) = r.pattern w s := by
  induction s with
  | red q x => exact r.rad_image ((Profile.mass_le_mass hs).trans h) hw i x
  | join s t a b =>
    obtain ⟨hs,ht⟩ := sup_le_iff.mp hs
    rw [pattern_join, pattern_join, (r.rad_filled h hw i X).pre_sup
        (r.den_le_pattern (h.trans hw) hs) (r.den_le_pattern (h.trans hw) ht),
      a hs, b ht]
  | meet s t a b =>
    obtain ⟨hs,ht⟩ := sup_le_iff.mp hs
    rw [pattern_meet, pattern_meet, (duo T).pre_inf, a hs, b ht]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
