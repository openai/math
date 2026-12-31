module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.IceblinkAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ReloadWash
import OAI.NumberTheory.Langlands.Reassemble
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MakingChange.Change
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Postage.Charges

/-! Using an iceblink -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT Recast

namespace Iceblink

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law] [BUP.Law] [U.CI]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}
variable {g : Focus O} {e : Spool f U} {a : O.Scope}
variable {d : O.Acc} {k : Mount e g} {r : Lens g} {u : a.Open}
variable (s : Iceblink d k r u) (i : a.Eye)

/-- Zeroth cohomology reading convention. -/
abbrev Convention (f : Starlight) (U : UFrame I) [U.CI] :=
  { h : (f.bankvault U).Gather (plan U (f.E U)) (fun _ => (f.money U).H0) //
    h.get = (f.vault U).H0 }

lemma convention (g : Focus O) : Nonempty (Convention f U) := by
  obtain ⟨h,t⟩ := PlayData.reassemble U _ (fun _ => g.ready.tails)
  exact ⟨h,t⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Reading one viewer of the exposure. -/
structure Page where
  sped : Gear O.future.cat (f.vault U).metal.C
  lines : Receipt O.future (f.bankvault U) (fun _ => g.gaze i.p) sped
  gel : PrismGel s.post (g.gaze i.p) s.accelerates sped
  reads (y : O.future.Gather (plan U (f.E U)) (fun _ => g.Γ i.p))
    (sy : y.get = sped.ac.seq (f.vault U).H0) :
    (⟨y,sy.symm ▸ (s.shape ▸ gel.flash)⟩ :
      Flash s.reel e.cast ((k.setup r u).eye i)).Upright

lemma page [Gear.Gels] : Nonempty (Page s i) := by
  obtain ⟨Q,t,v,-,w⟩ := s.cured i
  obtain ⟨j⟩ := receipt _ _ _ _ v
  exact ⟨Q,j,t,w⟩

variable {s i} (p : Page s i) (c : Convention f U)

abbrev Page.gather : O.future.Gather (plan U (f.E U)) (fun _ => g.Γ i.p) :=
  p.lines.gather c.val

lemma Page.ok : (p.gather c).get = p.sped.ac.seq (f.vault U).H0 :=
  congrArg p.sped.ac.seq c.prop

/-- Through this zeroth cohomology reading convention. -/
def Page.read : Flash s.reel e.cast ((k.setup r u).eye i) :=
  ⟨p.gather c,(p.ok c).symm ▸ (s.shape ▸ p.gel.flash)⟩

lemma Page.upright : (p.read c).Upright := p.reads _ (p.ok c)

omit [Serre.Available] [Db.Law] [BUP.Law] in
private lemma bright {A B : DGCat.{0}} [Stable A] [Stable B]
    {P : Price A.triCat} {Q : Price B.triCat}
    (f : Gear A B) (h : f.code.Shows P Q 1)
    {x y} (Hx : P.Icc 0 0 x) (j : f.h.obj x ≅ y) :
    Q.Icc 0 0 y :=
  let l : f.code.h.obj x ≅ y :=
    ((DMap.hMk _ ≪≫ eqToIso f.agrees).app x) ≪≫ j
  ⟨fun _ q => Q.high_iso (h.high (Hx.1 q)) l,Q.low_iso (h.low Hx.2) l⟩


variable (s i) in
lemma bright_plate (v) :
    (f.vault U).metal.price.Icc 0 0 (s.post.send.ac ((g.gaze i.p).ac (k.patrons v))) :=
  bright s.post.send s.post.showprice (live_plate k i v) (.refl _)

lemma Page.bright_sped (v) :
    (f.vault U).metal.price.Icc 0 0 (p.sped.ac (s.reel.acc (k.patrons v))) := by
  rw [← s.shape]
  have h := bright s.post.send s.post.showprice (live_plate k i v) (p.gel.iso.app _)
  exact h

lemma calibrated (g : Focus O) :
    ∃! v : Convention f U,
      MakingChange.Calibrated U (fun _ => f.chest U) (fun _ => g.ready.tails) v.val v.prop := by
  obtain ⟨v,p,t⟩ := MakingChange.calibrated U (fun _ => f.chest U) (fun _ => g.ready.tails)
  exact ⟨⟨v,p⟩,t,fun w q => Subtype.ext
    (MakingChange.unique U _ _ w.val v w.prop p q t)⟩


end Iceblink


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
