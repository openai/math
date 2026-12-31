module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Sunlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Swing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Anchor

/-! # Same-width test comparison -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
local notation "O" => f.bare U F m c
variable {a : (f.bare U F m c).Scope} {e : Spool f U}

abbrev Objective.Scope.sun (a : (f.bare U F m c).Scope)
    {w} (s : (O).edict.Sunlet w 0) (h : a.Allows w 0) : a.Eye :=
  ⟨s.packet,s.rank,h⟩

open Objective.Scope
structure StarFinder.Peers (g : StarFinder f U F m c) (i j : a.Eye) where
  δ : IsoA i.raw j.raw
  swing : Swing i.w (widen a.top i) (widen a.top j) δ
  skates : Slate.Skates F False i.w (g.foot i) (g.foot j) (g.bundleWire g i j δ)
  test : AI (g.focus.Γ i.p) (g.focus.Γ j.p)
  base : (test.app (O).seed).hom ≫ₐ (g.snap j).hom = (g.snap i).hom ≫ₐ δ.hom

class EquinoxLaw : Prop where
  sunlet {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I}
    {p s d F m} :
    (f.years I).Age U p s d F m →
    ∀ c w, F.White w →
    Nonempty ((f.bare U F m c).edict.Sunlet w 0)
  peers {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
    {p s d F m c} :
    (f.years I).Age U p s d F m →
    ∀ (g : StarFinder f U F m c) {a : (f.bare U F m c).Scope}
      (i j : a.Eye), i.w = j.w → Nonempty (g.Peers i j)

section

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F' : AF S E} {C : TriCat.{0}} {I' : Type*}
  {v : Album F' C I'} {y : ActionA E S} {z : (ActionA.regular S).ModData y F'}
  {A : Active F'} {T : Store.{0}} {d : Stored T A} {r : T.Region}

omit [Serre.Available] [Db.Law] in
lemma wire_square (s : v.SetUp z d r)
    {i j : I'} (t : AT (v.view i) (v.view j))
    (δ : Mor (F' (v.wire i)) (F' (v.wire j)))
    (h : (v.read i).hom ≫ₐ t.app v.seed = δ ≫ₐ (v.read j).hom)
    (X : S) :
    (s.stage.run i X).hom ≫ₐ t.app (s.stage.w X) = A.wr δ X ≫ₐ (s.stage.run j X).hom := by
  refine s.stage.wire_formula s.stage (t.pre s.stage.cast) δ ?_ s.shared.bank s.shared.gen X
  apply ((v.view j).iso s.chair).hom_isIso.cancel_right.mp
  change (_ ≫ₐ t.app _) ≫ₐ _ = _
  erw [Mor.seq_assoc, AF.iso_hom, ← t.natural,
    ← Mor.seq_assoc, s.chair_eq, Mor.seq_assoc δ, s.chair_eq]
  exact h

end

namespace StarFinder.Peers
variable {g : StarFinder f U F m c} {i j : a.Eye} (p : g.Peers i j)

abbrev changeWire := g.bundleWire g i j p.δ

lemma seed :
    (g.lens.read i).hom ≫ₐ (p.test.app (O).seed).hom =
    p.changeWire.hom ≫ₐ (g.lens.read j).hom := by
  change ((g.row i).inv ≫ₐ (g.snap i).inv) ≫ₐ _ =
    ((g.row i).inv ≫ₐ p.δ.hom ≫ₐ (g.row j).hom) ≫ₐ (g.row j).inv ≫ₐ (g.snap j).inv
  rw [Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,IsoA.hom_inv_seq]
  congr 1
  apply (g.snap i).hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv_seq,← Mor.seq_assoc,← p.base,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid]

lemma read (k : Mount e g.focus) (X : f.A U) :
    (k.read g.lens i.p i.live X).hom ≫ₐ (p.test.app (k.world X)).hom =
    e.toEcho.A.wr p.changeWire.hom X ≫ₐ (k.read g.lens j.p j.live X).hom := by
  have op : (O).all.Open := ⟨⟨_,_,(widen a.top i).ok⟩,fun _ _ => trivial⟩
  exact wire_square (k.setup g.lens op) (i := widen a.top i) (j := widen a.top j)
    p.test.hom p.changeWire.hom p.seed X

end StarFinder.Peers

open Camera
namespace StarFinder
variable (g : StarFinder f U F m c) (i : a.Eye) (b : (f.bare U F m c).fol.thread)

def step :
    IsoA (g.lens.wire i ⊗ₒ f.via U b) (g.focus.full (install (O) b) i.p i.live) :=
  ((f.via U).mul _ b).trans ((f.via U).iso (g.bound.rollout _ b _ i.live))

/-- Read at an installed vertex. `step` is the explicit yearly rewiring and
`snapIso` is the frame. This is canonical without actor installation. -/
def installed :
    IsoA (f.see U (g.lens.wire i ⊗ₒ f.via U b)) (g.focus.Γ i.p ((O).gen.obj (install (O) b))) :=
  ((f.see U).iso (g.step i b)).trans (g.snapIso (install (O) b) i.p i.live).symm

lemma frame :
    (g.installed i b).hom ≫ₐ g.focus.frame (install (O) b) i.p i.live =
    (f.see U).map (g.step i b).hom := by
  change (_ ≫ₐ (g.snapIso (install (O) b) i.p i.live).inv) ≫ₐ (g.snapIso _ _ _).hom = _
  rw [Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  rfl

lemma install_read (k : Camera e g.focus) :
    (k.read g.lens i.p i.live (f.via U b)).hom ≫ₐ (g.focus.Γ i.p).map (k.anchor b).hom =
    (g.installed i b).hom := by
  apply (Focus.mono g.sharp (install (O) b) i.p i.live).cancel.mp
  erw [Mor.seq_assoc,k.anchor_frame,g.frame]
  change (f.see U).map ((aid _ ▷ₐ _) ≫ₐ _) = _
  rw [tMap_aid,Mor.aid_seq]
  rfl


variable {g i}
lemma Peers.install {j : a.Eye} (p : g.Peers i j) (k : Mount e g.focus) :
    (g.installed i b).hom ≫ₐ (p.test.app _).hom =
    e.toEcho.A.wr p.changeWire.hom (f.via U b) ≫ₐ (g.installed j b).hom := by
  erw [← g.install_read i b k.toCamera,← g.install_read j b k.toCamera,
    Mor.seq_assoc,p.test.natural,← Mor.seq_assoc,p.read k,Mor.seq_assoc]

end StarFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
