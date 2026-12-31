module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera

/-! # Reading spectator anchors -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}
variable (e : Spool f U) (g : Focus O)

lemma sign_row (x p h) : (sign e g).row x p h = g.frame x p h := by
  let z := g.l.wire x p h
  have k : ((sign e g).c.tie z).hom = aid _ := by
    let P := U.ranked (fun _ => f.W.C)
    exact P.map_aid _
  unfold Folio.Prompt.row
  erw [k,Mor.seq_aid]
  rfl

variable {e g} {a : O.Scope}
namespace Camera

open CategoryTheory.Langlands

variable (k : Camera e g) (r : Lens g)

abbrev world := k.showpiece.action.left O.seed

variable (p : O.Token) (h : O.fol.roll.live O.root p)

abbrev peek : Periscope (f.see U) k.showpiece.action e.z.act O.seed :=
  ⟨g.Γ p,(r.cells p h).wire,(r.cells p h).read,k.cue.mod p⟩

/-- Album reading extended to an extra passive wire. -/
abbrev read (X : f.A U) : IsoA
    (f.see U ((r.cells p h).wire ⊗ₒ X))
    (g.Γ p (k.world X)) :=
  (k.peek r p h).go e.q X

lemma grow (X : f.A U) :
    (k.read r p h X).hom ≫ₐ k.cue.grow O.root p h X =
      (f.see U).map ((r.cells p h).ι ▷ₐ X) := by
  apply (e.q.move ((r.cells p h).wire) X).hom_isIso.cancel_left.mp
  erw [← e.q.natural ((r.cells p h).ι) (aid X)]
  unfold Folio.Prompt.Cue.grow
  erw [sign_row]
  change _ ≫ₐ ((e.q.move ((r.cells p h).wire) X).inv ≫ₐ
    (e.z.act.right X).map ((r.cells p h).read).hom ≫ₐ
      ((k.cue.mod p).move O.seed X).hom) ≫ₐ
    _ ≫ₐ (e.z.act.right X).map (g.frame O.root p h) ≫ₐ _ = _
  erw [Mor.seq_assoc (IsoA.inv _), IsoA.hom_inv_seq, Mor.seq_assoc,
    IsoA.hom_inv_seq, ← Mor.seq_assoc, ← AF.map_seq, (r.cells p h).via]
  rfl

lemma static : Periscope.Static (k.roles r a).reading e.q e.toEcho.d (f.zone U) := by
  intro X Y u b
  obtain ⟨z,h⟩ := k.plays.static O.root u b
  refine ⟨z,fun i => ?_⟩
  let p := k.read r i.p i.live Y
  have cp : (k.cue.grow O.root i.p i.live Y).Monic := by
    have q := e.shared.scale.exact.map_monic ((tRight_exact Y).map_monic (r.cell i).mono)
    erw [← p.inv_hom_seq (k.cue.grow O.root i.p i.live Y), k.grow r i.p i.live Y]
    exact p.inv_monic.seq q
  apply cp.cancel.mp
  erw [Mor.seq_assoc,h i.p i.live,← Mor.seq_assoc,k.grow r i.p i.live X,Mor.seq_assoc,k.grow r i.p i.live Y]
  exact (e.toEcho.A.wl_natural _ _).symm

lemma natural {X Y} (d : Mor X Y) :
    (f.see U).map ((r.cells p h).wire ◁ₐ d) ≫ₐ (k.read r p h Y).hom =
      (k.read r p h X).hom ≫ₐ (g.Γ p).map (k.world.map d) :=
  (k.peek r p h).go_natural e.q d

variable (b : O.fol.thread)

/-- Seed with a passive battery attached (auxiliary unit tensor battery). -/
abbrev install (O : Objective (f.years I) U F m) (b : O.fol.thread) :=
  O.fol.plus O.root b

abbrev anchor : IsoA (k.world (f.via U b)) (O.gen.obj (install O b)) :=
  k.cue.sit O.root b

lemma anchor_frame :
    (k.read r p h (f.via U b)).hom ≫ₐ
      (g.Γ p).map (k.anchor b).hom ≫ₐ g.frame (install O b) p h =
    (f.see U).map ((r.cells p h).ι ▷ₐ f.via U b ≫ₐ
      ((sign e g).step O.root b p h).hom) := by
  erw [← sign_row e g, k.plays.seat O.root b p h, ← Mor.seq_assoc, k.grow r p h]
  exact ((f.see U).map_seq ..).symm

end Camera

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
