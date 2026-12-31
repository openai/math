module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Sponge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Sponge.Out
import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.EnvelopeSelect

/-!
# Transmitting fresh symmetries

Realize each by a reversible pair of arrows, which are filtered by
the pressure being used in grading. Thus they transfer, still inverses,
acting through both ambient grading and the slots under consideration.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Combinatorics.Langlands

open Gr ArithmeticIntersections
open scoped Ac

variable {I : Type} {U : UFrame I}

/-- A symmetry pair through an ambient access induces a slot symmetry
as soon as its action on gut has the right inequality. -/
private theorem slot_swizzle {L S : I → Type} {M : Type}
    [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {g : GradeAccess L M} {x : g.Raw} {y : M} {r : ∀ i, S i → L i}
    {n : I → ℕ} {a : ∀ i, RankStair (n i) (S i)}
    (hs : g.Sound) (h : g.SlotOK U a x y r)
    {f : ∀ i, S i → S i} (hf : ∀ i z, rk (f i z) = rk z)
    {P : RankHom g.Raw g.Raw} (hp : P.scale = 1)
    {Q : RankHom M M} (hq : Q.scale = 1)
    (hw : ∀ u v, g.write u v → g.write (P u) (Q v))
    (hg : ∀ u : ∀ i, S i, P (g.gut fun i => r i (u i)) ≤ g.gut fun i => r i (f i (u i))) :
    Nonempty (Swizzle (g.slot x y r) f) := by
  have le (u : ∀ i, S i) :
      P ((g.slot x y r).gut u).val ≤ ((g.slot x y r).gut fun i => f i (u i)).val := by
    rw [h.slot_val, h.slot_val]
    exact hg u
  have px : P x = x := by
    have m := (le ⊤).trans (RankUnit.le _)
    rw [h.gut_top] at m
    exact eq_of_le_of_rk_ge m (by rw [P.rk_apply,hp,one_mul])
  have xy : g.write x y := h.write_top
  have qy : Q y = y :=
    hs.unique (px ▸ hw x y xy : g.write x (Q y)) xy
  refine ⟨P.onUnit hp px, Q.onUnit hq qy, rfl,rfl,fun u => ?_, hw _ _⟩
  refine eq_of_le_of_rk_ge (by exact le u) ?_
  rw [RankHom.rk_apply, show (P.onUnit hp px).scale = 1 from rfl, one_mul]
  exact (tendsto_nhds_unique (h.tendsto_rk _) ((h.tendsto_rk u).congr fun i => by rw [hf])).le

private def byOrder {L : Type} [Lattice L] [BoundedOrder L] [Ranked L]
    (e : L ≃o L) (he : ∀ x, rk (e x) = rk x) : RankHom L L where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by rw [he,one_mul]

private theorem byGap {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (f g : L → L) (hf : ∀ x y, gap (f x) (f y) ≤ gap x y)
    (hg : ∀ x y, gap (g x) (g y) ≤ gap x y)
    (h : g ∘ f = id) (k : f ∘ g = id) :
    ∃ P : RankHom L L, P.scale = 1 ∧ ∀ x, P x = f x := by
  have eq (x y) : gap (f x) (f y) = gap x y := by
    refine le_antisymm (hf x y) (le_trans ?_ (hg _ _))
    exact le_of_eq (congrArg₂ gap (congrFun h x).symm (congrFun h y).symm)
  let e : L ≃o L := { toFun := f
                      invFun := g
                      left_inv := congrFun h
                      right_inv := congrFun k
                      map_rel_iff' := by
                        intro x y
                        change f x ≤ f y ↔ x ≤ y
                        rw [← gap_eq_zero, eq, gap_eq_zero] }
  refine ⟨byOrder e ?_,rfl,fun _ => rfl⟩
  intro x
  have gap : gap (e x) (e ⊥) = _ := eq x ⊥
  simpa [Langlands.gap] using gap

namespace Sponge.Out

variable {g : I → Geo} {κ : ∀ i, Skyview (g i)}
    {r : Recipe U g κ} {A : I → Base} [∀ i, (A i).Valid]
    {V : ∀ i, View (A i)}
    {s : Sponge r V} {B : Base} [B.Valid]
    {Z : Target V B} {b : I → Bins}
    {w : ℝ} {X : Crumb} {W : Window}
    (h : s.Out Z b)
include h

omit [B.Valid] in
private theorem inv {u v : Arrows V w w}
    (hu : s.E.Admits U w w u) (hv : s.E.Admits U w w v)
    (hi : ∀ᶠ i in U.f, u i ≫ₐ v i = aid _) :
    Z.lift w w u ≫ₐ Z.lift w w v = aid _ ∧
      Z.push w w v ∘ Z.push w w u = id := by
  have iu := h.sel.admits hu
  have iv := h.sel.admits hv
  have ia : (s.E.source r.Y b).Admits U w w (fun _ => aid _) := by
    refine ⟨hu.src,hu.src,Eventually.of_forall fun i j => ?_⟩
    simp
  rw [← h.tr.lift_comp iu iv, ← h.tr.push_comp iu iv]
  exact ⟨(h.tr.lift_congr ia (hi.mono fun _ => Eq.symm)).symm.trans (h.tr.lift_id hu.src),
    (h.tr.push_congr ia (hi.mono fun _ => Eq.symm)).symm.trans (h.tr.push_id hu.src)⟩

variable {u v : Arrows V w w} {f : r.Gate}

omit [B.Valid] in
private theorem isos (k : s.Turn f w u v) :
    (∃ P : RankHom (Z.Raw w) (Z.Raw w), P.scale = 1 ∧ ∀ x, P x = Z.push w w u x) ∧
    ∃ e : IsoA (Z.t.T w).obj (Z.t.T w).obj, e.hom = Z.lift w w u := by
  obtain ⟨a,d⟩ := h.inv k.admits k.back (k.inv.mono fun _ => And.left)
  obtain ⟨a',d'⟩ := h.inv k.back k.admits (k.inv.mono fun _ => And.right)
  exact ⟨byGap _ _ (h.tr.push_gap (h.sel.admits k.admits))
    (h.tr.push_gap (h.sel.admits k.back)) d d', ⟨_,_,a,a'⟩, rfl⟩

private theorem turnDry (hw : X.mass < w) (hf : r.Fixed f) :
    Nonempty (Swizzle ((s.cake Z).dry w X) (fun i => (r.dStage X i).push (r.port f i))) := by
  obtain ⟨u,v,k⟩ := h.valid.turn hf (X.mass_pos.trans hw)
  obtain ⟨⟨P,hP,p⟩,e,ee⟩ := h.isos k
  let iso := (Z.t.T w).iso
  let d := iso.symm.trans ((B.R.η.iso e).trans iso)
  have ed : d.hom = Z.liftG w w u := by rw [Target.liftG,← ee]; rfl
  let Q : RankHom (Z.Cut w) (Z.Cut w) :=
    byOrder d.sub (fun _ => (len _).sb_push_monic d.hom_monic _)
  have hu := h.sel.admits k.admits
  apply slot_swizzle (Z.drySound _) (h.drySlot hw).toSlotOK (fun i => Rack.rk_push _ _)
    hP (Q := Q) rfl
  · intro x y eq
    change (Z.dryAccess w).write (P x) (d.hom.push y)
    rw [p,ed]
    exact ⟨h.tr.push_visible hu eq.1,(h.tr.send_push hu eq.1).trans (congrArg _ eq.2)⟩
  · intro x
    rw [p]
    exact (h.tr.push_gut hu _).trans ((h.tr.dryAccess (fit_nonneg hw)).mono
      ((k.dry hw).mono fun _ hi => (hi _).le))

private theorem turnWet (hw : X.mass < w) (hp : openSky U g W.p) (hf : r.Fixed f) :
    Nonempty (Swizzle ((s.cake Z).wet w X W) (fun i => (r.wStage X W i).push (r.port f i))) := by
  obtain ⟨u,v,k⟩ := h.valid.turn hf (X.mass_pos.trans hw)
  obtain ⟨e,ee⟩ := (h.isos k).2
  let d := (B.P.reduce W.p W.a W.b).iso e
  let Q : RankHom (Z.Win w W.p W.a W.b) (Z.Win w W.p W.a W.b) :=
    byOrder d.sub (fun _ => B.R.deg_push_of_monic d.hom_monic _)
  have hu := h.sel.admits k.admits
  obtain ⟨_,wa,-⟩ := h.tr.wetAccess (fit_nonneg hw) W.p W.a W.b
  have slot : Nonempty (Swizzle
      (Z.wetSlot w W.p W.a W.b (wideCrumb X) (s.wet w X W))
      (fun i => (r.wStage X W i).push (r.port f i))) := by
    refine slot_swizzle (Z.wetSound ..) (h.wetSlot hw hp).toSlotOK (fun i => Rack.rk_push _ _)
      (P := Q) rfl (Q := Q) rfl (fun _ _ => congrArg Q) (fun x => ?_)
    have ed : d.hom = (B.P.reduce W.p W.a W.b).map (Z.lift w w u) := by rw [← ee]; rfl
    change d.hom.push _ ≤ _
    rw [ed]
    exact (h.tr.lift_wet hu W.p W.a W.b _).trans (wa.mono
      ((k.wet hw hp).mono fun _ hi => (hi _).le))
  obtain ⟨a⟩ := slot
  exact ⟨a.raw,a.raw,a.one,a.one,a.gut,congrArg a.raw⟩

private theorem cake_valid : (s.cake Z).Valid b where
  tape := h.tape
  mult := h.mult
  dry := h.dry
  wet := h.wet
  travels := h.travels
  plinth := h.plinth
  turnDry := h.turnDry
  turnWet := h.turnWet
  factor := h.factor
  proxy hw := h.proxy hw

end Sponge.Out

/-- Extraction from the graded sponge. -/
public theorem Sponge.Valid.serve [Gr.API]
    {g : I → Geo} {κ : ∀ i, Skyview (g i)} {r : Recipe U g κ}
    {A : I → Base} [∀ i, (A i).Valid] {V : ∀ i, View (A i)}
    {s : Sponge r V} (hs : s.Valid)
    {B : Base} [B.Valid] (rb : Base.Relay U A B) (hp : B.P.Valid) :
    ∀ᶠ b in Bins.many U, r.Served b := by
  filter_upwards [hs.env.many_selected (hs.good.mono fun _ hi => hi.regular)] with b hb
  obtain ⟨Z,tr,t⟩ := Gr.API.grade U V B _ rb hs.good hb.balanced
  have hout : s.Out Z b := ⟨hs,hp,hb,tr,t⟩
  exact ⟨B,inferInstance,_,_,hout.cake_valid⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
