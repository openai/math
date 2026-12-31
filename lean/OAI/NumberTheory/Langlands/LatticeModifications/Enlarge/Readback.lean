module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Mail
public import OAI.NumberTheory.Langlands.LatticeModifications.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.Ledger

import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High

/-!
# Vanishing readings, after sending into a larger category

Compare tags on an arrow here and on the sent arrow. This will be used to
give a criterion for authenticating an arrow in the larger category as the
sent record.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory _root_.Filter DG Emission Oriel WhFull
open Wage
open scoped Ac

-- Keep large parameters folded.
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
  {P : Bonus.Port K T} {c : Seal.Mode}

variable {m : Mail (P.x.venue P.U c P.F P.m)} {r : Reader P c}

/-- Extend observation of arrows. Frames at the sent root are by definition
via this rewind iso followed by the given frames. -/
structure Readback (m : Mail (P.x.venue P.U c P.F P.m)) (r : Reader P c) where
  see : r.Site → (m.room.C.Obj ⥤ r.Y.metal.C.Obj)
  rewind : ∀ x, r.see x ≅ m.send.h ⋙ see x

namespace Readback

variable (a : Readback m r) {w : Word P} {γ : r.root ≅ gen P c w}

/-- Evaluation-frame identification on the sent generator. By rewind. -/
def frame (x : r.Site) (h : r.live x) :
    (a.see x).obj (m.send.h.obj r.root) ≅
      r.Y.up.obj (deposit P (r.stamp x)) :=
  ((a.rewind x).app _).symm ≪≫ r.frame x h

/-- Evaluation of an arrow is the indicated subobject, through this frame. -/
def Reads (x : r.Site) (h : r.live x) (u : r.ticket x) (Q : Fee P)
    {B : m.room.C.Obj} (k : B ⟶ m.send.h.obj r.root) : Prop :=
  Shows P r.Y (r.stamp x) Q u ((a.see x).map k) (a.frame x h).hom

lemma reads_iff (x h u Q) {B W : m.room.C.Obj}
    (i : m.send.h.obj r.root ≅ W)
    (e : (a.see x).obj W ≅ r.Y.up.obj (deposit P (r.stamp x)))
    (frame : a.frame x h = (a.see x).mapIso i ≪≫ e)
    (k : B ⟶ W) :
    a.Reads x h u Q (k ≫ i.inv) ↔
      Shows P r.Y (r.stamp x) Q u ((a.see x).map k) e.hom := by
  unfold Reads Shows
  rw [frame,Iso.trans_hom,Functor.mapIso_hom,Category.assoc,
      ← Functor.map_comp_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

/-- A set of observations sufficient to specify any arrow seen as pure
monic there, given target. As for `Licence.Watch.Detects`. -/
def Detects (S : Set r.Site) : Prop :=
  ∀ ⦃X Y Z : m.room.C.Obj⦄ ⦃f : X ⟶ Z⦄ ⦃k : Y ⟶ Z⦄,
  (∀ x ∈ S, r.Y.metal.Dawn ((a.see x).map f) ∧
    Same ((a.see x).map f) ((a.see x).map k)) →
  Same f k

structure Authorized (w : Word P) (γ : r.root ≅ gen P c w) : Prop where
  good : r.Y.Good 1
  redeem : r.Redeems w γ
  supports (x) : P.F.supports (r.qty x)
  detects (S) : (∀ᶠ q in upper P.F, ∃ x ∈ S, r.qty x = q ∧ r.rank x = 1) → a.Detects S

private lemma reads_send {A : Wage.room P c} (f : A ⟶ r.root)
    (x h u Q) (hr : r.Reads x h u Q f) :
    a.Reads x h u Q (m.send.h.map f) := by
  have e : Same ((a.see x).map (m.send.h.map f) ≫ (a.frame x h).hom)
      ((r.see x).map f ≫ (r.frame x h).hom) := by
    refine ⟨((a.rewind x).app A).symm, ?_⟩
    exact (a.rewind x).inv.naturality_assoc f _
  unfold Reads Shows
  rw [← Category.assoc]
  apply (e.post _).trans
  rw [Category.assoc]
  exact hr

variable {a} {B B' : m.room.C.Obj}
  {k : B ⟶ m.send.h.obj r.root} {k' : B' ⟶ m.send.h.obj r.root}

private lemma Reads.unique {x h u Q}
    (l : a.Reads x h u Q k) (l' : a.Reads x h u Q k') :
    Same ((a.see x).map k) ((a.see x).map k') := by
  unfold Reads Shows at *
  exact Same.cancel (a.frame x h ≪≫ r.Y.up.mapIso u.bridge).hom (l.trans l'.symm)

lemma Reads.of_same {x h u Q} (l : a.Reads x h u Q k) (e : Same k k') :
    a.Reads x h u Q k' :=
  ((e.symm.map (a.see x)).post _).trans l

private lemma Reads.dawn {x h u Q} (l : a.Reads x h u Q k)
    (good : r.Y.Good 1) : r.Y.metal.Dawn ((a.see x).map k) := by
  apply Metal.Dawn.cancel (a.frame x h ≪≫ r.Y.up.mapIso u.bridge)
  exact (good.dawn (u.wage Q).incl_monic).of_same (Same.symm l)

variable (a) (t : XP.Narrow P.x) (ρ y : ℚ)

/-- The reading certificate of an arrow at this order. -/
structure Reading {B : m.room.C.Obj} (k : B ⟶ m.send.h.obj r.root) : Prop where
  reads (x h u Q) :
    XP.Live P.F ρ (r.qty x) y →
    r.Takes (r.qty x) (badge P t ρ y) Q →
    a.Reads x h u Q k
  viable (x) : r.live x → XP.Live P.F ρ (r.qty x) y →
    Nonempty (r.ticket x) ∧ ∃ Q, r.Takes (r.qty x) (badge P t ρ y) Q
  dawn (x) : r.live x → XP.Live P.F ρ (r.qty x) y →
    r.Y.metal.Dawn ((a.see x).map k)
  sparse :
    ∀ᶠ q in upper P.F, ∃ x, r.qty x = q ∧ r.rank x = 1 ∧ XP.Live P.F ρ q y ∧
      ∃ h u Q, r.Takes q (badge P t ρ y) Q ∧ a.Reads x h u Q k

variable {a t ρ y}

lemma Reading.of_same (R : a.Reading t ρ y k) (e : Same k k') :
    a.Reading t ρ y k' := by
  refine ⟨fun x h u Q l t => (R.reads x h u Q l t).of_same e, R.viable,
    fun x h l => (R.dawn x h l).of_same (e.map _), ?_⟩
  filter_upwards [R.sparse] with q h
  obtain ⟨x,rfl,one,l,h,u,Q,take,read⟩ := h
  exact ⟨x,rfl,one,l,h,u,Q,take,read.of_same e⟩

theorem Authorized.reading [AwardLaw] (v : a.Authorized w γ)
    {b s z} (hb : t.Backed P.U P.F ρ P.m b s)
    {A : Wage.room P c} {f : A ⟶ r.root}
    (hf : Wh t P.U P.F ρ P.m c z w y (f ≫ γ.hom)) :
    a.Reading t ρ y (m.send.h.map f) := by
  have hy : 0 ≤ y := hf.choose
  have award := AwardLaw.award hb hy v.redeem
  have reads (x h u Q) (l : XP.Live P.F ρ (r.qty x) y)
      (take : r.Takes (r.qty x) (badge P t ρ y) Q) :
      a.Reads x h u Q (m.send.h.map f) := by
    exact reads_send _ f _ _ _ _ (award.sees hf x h u Q l take)
  have viable x h l := And.intro (v.redeem.ticket x h)
    (v.redeem.issue _ (r.qty x) (award.sq _ l))
  refine ⟨reads,viable,fun x h l => ?_,?_⟩
  · obtain ⟨⟨u⟩,Q,take⟩ := viable x h l
    exact (reads x h u Q l take).dawn v.good
  · obtain ⟨_,g⟩ := hb
    filter_upwards [upper_live g.age.nonempty g.lit.pos hy] with q l
    obtain ⟨x,rfl,h,one⟩ := v.redeem.viable _ l.white
    obtain ⟨⟨u⟩,Q,take⟩ := viable x h l
    exact ⟨x,rfl,one,l,h,u,Q,take,reads x h u Q l take⟩

theorem Reading.same_of_evals (R : a.Reading t ρ y k)
    {S} (d : a.Detects S)
    (h : ∀ x ∈ S, r.live x ∧ XP.Live P.F ρ (r.qty x) y ∧
          Same ((a.see x).map k) ((a.see x).map k')) :
    Same k k' :=
  d fun x m => ⟨R.dawn x (h x m).1 (h x m).2.1, (h x m).2.2⟩

theorem Reading.same_of_reads (R : a.Reading t ρ y k)
    {S} (d : a.Detects S)
    (h : ∀ x ∈ S, XP.Live P.F ρ (r.qty x) y ∧
      ∃ h u Q, r.Takes (r.qty x) (badge P t ρ y) Q ∧ a.Reads x h u Q k') :
    Same k k' :=
  R.same_of_evals d fun x m =>
    let ⟨l,h,u,Q,take,reads⟩ := h x m
    ⟨h,l,(R.reads x h u Q l take).unique reads⟩

theorem Reading.same_of_sparse (R : a.Reading t ρ y k)
    (v : a.Authorized w γ)
    (s : ∀ᶠ q in upper P.F, ∃ x, r.qty x = q ∧ r.rank x = 1 ∧
      ∃ h u Q, r.Takes q (badge P t ρ y) Q ∧ a.Reads x h u Q k') :
    Same k k' := by
  refine R.same_of_reads (v.detects {x | _} ?_) (fun _ => id)
  filter_upwards [R.sparse,s] with q r e
  obtain ⟨_,_,_,l,_⟩ := r
  obtain ⟨x,rfl,one,reads⟩ := e
  exact ⟨x,⟨l,reads⟩,rfl,one⟩

theorem Reading.high (R : a.Reading t ρ y k) (v : a.Authorized w γ) :
    ∀ᶠ q in (atTop : Filter (P.F → ℚ)), ∀ x, P.F.pack (r.qty x) = q →
      r.live x ∧ XP.Live P.F ρ (r.qty x) y := by
  filter_upwards [eventually_map.mp R.sparse,eventually_ge_atTop (fun _ => 1)] with q e p
  rintro x rfl
  obtain ⟨_,_,_,l,_⟩ := e
  rw [(v.supports x).extend_pack] at l
  exact ⟨v.redeem.inside x fun i hi => one_pos.trans_le (p ⟨i,hi⟩),l⟩

theorem Reading.same_of_high (R : a.Reading t ρ y k) (v : a.Authorized w γ)
    (s : ∀ᶠ q in (atTop : Filter (P.F → ℚ)), ∀ x, P.F.pack (r.qty x) = q →
      ∀ h u Q, r.Takes (r.qty x) (badge P t ρ y) Q → a.Reads x h u Q k') :
    Same k k' := by
  apply R.same_of_sparse v
  apply eventually_map.mpr
  filter_upwards [eventually_map.mp R.sparse,s] with q e test
  obtain ⟨x,e,one,l,h,u,Q,take,_⟩ := e
  exact ⟨x,e,one,h,u,Q,take,test _ (by rw [e,P.F.pack_extend]) _ _ _ (by rw [e]; exact take)⟩

end Readback
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
