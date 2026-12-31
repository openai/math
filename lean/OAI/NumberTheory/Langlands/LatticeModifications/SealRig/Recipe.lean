module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Tip
public import OAI.NumberTheory.Langlands.DG.Shape.TensorUnit
public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Saturate
public import OAI.NumberTheory.Langlands.DG.Morita

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Tile

open Shape

namespace Invert

inductive Want : ∀ {i j}, arrow.edge i j → Prop
  | it : Want arrow.gen

def marks : arrow.Marks where
  mark := Want
  arrow := by
    rintro _ _ _ ⟨⟩
    exact arrow.arrow_gen

theorem holds {D : DGCat} (x : Diag arrow D) :
    marks.Holds x ↔ IsIso x.arr :=
  ⟨fun h => h _ Want.it, by rintro h _ _ _ ⟨⟩; exact h⟩

end Invert

/-- Which operation. -/
inductive Tile (I : Type) (m : Seal.Mode) : Type
  | mark
  | cut (i : I) (c : ℝ)
  | up (allow : m.up)
  | down (allow : m.down)

namespace Tile

variable {I : Type} {m : Seal.Mode}

/-- Boundary shape. -/
@[instance_reducible] def start : Tile I m → Shape
  | mark => arrow
  | cut .. => one
  | up .. => seq
  | down .. => twr

/-- Cell shape. -/
@[instance_reducible] def cell : Tile I m → Shape
  | mark => Invert.marks.add
  | cut .. => arrow
  | up .. => Tip.roof seqGraph true
  | down .. => Tip.roof twrGraph false

/-- Inclusion of boundary. -/
def incl : (t : Tile I m) → t.start.Hom t.cell
  | mark => Invert.marks.incl
  | cut .. => one.atVertex (K := arrow) true
  | up .. => Tip.along seqGraph true false
  | down .. => Tip.along twrGraph false true

end Tile

variable {D : DGCat.{0}} [Stable D]

/-- High-cut inclusion: high source, low cone. -/
def Cut (P : Price D.triCat) (c : ℝ) (x : Diag arrow D) : Prop :=
  P.High c (x.ob false) ∧ ∃ Z, ∃ g : x.ob true ⟶ Z, D.Tri x.arr g ∧ P.Low c Z

/-- Colimit cocone for a direct summit. -/
def Up (P : Price D.triCat) (x : Diag arrow (seq ⤇ D)) : Prop :=
  P.DirectSummit (x.ob false).ob (x.ob false).step ∧ seq.IsColim x.arr

/-- Limit cone for an inverse summit. -/
def Down (P : Price D.triCat) (x : Diag arrow (twr ⤇ D)) : Prop :=
  P.InverseSummit (x.ob true).ob (x.ob true).back ∧ twr.IsLim x.arr

/-- The permitted evaluations of a tile. -/
def Allow {I : Type} {m : Seal.Mode} (P : I → Price D.triCat) :
    (t : Tile I m) → Diag t.cell D → Prop
  | .mark, _ => True
  | .cut i c, x => Cut (P i) c x
  | .up _, x => ∃ i, Up (P i) ((Tip.read seqGraph true D).obj x)
  | .down _, x => ∃ i, Down (P i) ((Tip.read twrGraph false D).obj x)

end Tile

section Recipe

/-!
# Recipe: the literal transfinite construction

A `Recipe` witnesses the following.

* Start at the generators with their evaluation.
* Form a continuous chain of presentations of length omega_1.
* Each step: pass to a free stable hull; then freely adjoin all the
operations required by evaluation (`Tile`, `Allow`).
* At the colimit also take a free stable hull.

Here the operations are: invert arrows where evaluation invertible;
adjoin high-cut arrows; adjoin cocones for direct summits (and cones
for inverse); mode governs summit availability. Attach one cell for each requested operation
with a prescribed evaluation, by choosing a permitted
model once and for all as function of operation and evaluation on
the boundary.
-/

open SealCell

/-- Embedding inducing equivalence on mapping into stable categories. -/
def Free {K L : Shape} (r : K ⟶ L) : Prop := r.Mono ∧ r.Morita

/-- Selected from the fiberwise solutions. -/
def Preferred {α β : Type} (f : β → α) (q : β → Prop) (b : β) : Prop :=
  q b ∧ ∀ h : ∃ z, f z = f b ∧ q z, h.choose = b

lemma Preferred.unique {α β : Type} {f : β → α} {q : β → Prop} (a : α)
    (h : ∃ z, f z = a ∧ q z) :
    ∃! z, f z = a ∧ Preferred f q z := by
  have aux (y) (e : f y = a) :
      (∀ g : ∃ z, f z = f y ∧ q z, g.choose = y) ↔ h.choose = y := by
    subst a
    exact ⟨fun k => k h, fun k _ => k⟩
  obtain ⟨e,p⟩ := h.choose_spec
  exact ⟨_,⟨e,p,(aux _ e).mpr rfl⟩, fun _ k => ((aux _ k.1).mp k.2.2).symm⟩

/-- The cellular site. -/
@[instance_reducible]
def site (B : SealBase) (m : Seal.Mode) : Site B.T.bar where
  I := Tile B.I m
  A := Tile.start
  B := Tile.cell
  tile := Tile.incl
  ok t r := Preferred (t.incl.pull B.T).obj (Allow B.price t) (run r)
  free := Free

/-- Presentation with evaluation. -/
abbrev stage {K : Shape} {T : DGCat.{0}} (x : Diag K T) : Over T.bar := Over.mk (key x)

attribute [local instance] DG.hasColimits_shape

variable (B : SealBase) (m : Seal.Mode)

/-- Free stable hull, then free attachment (pushout, all cells). -/
structure Leap {X Y : Over B.T.bar} (f : X ⟶ Y) where
  cat : DGCat.{0}
  [stable : Stable cat]
  eval : Enh cat B.T
  unit : X ⟶ stage eval
  free : Free unit.left
  iso : (site B m).attach (stage eval) ≅ Y
  step : (unit ≫ (site B m).toAttach _) ≫ iso.hom = f

attribute [instance] Leap.stable

/-- How a category with evaluation and generators is obtained by the recipe. -/
structure Recipe {S : DGCat.{0}} [Stable S] (x : Diag B.K S) (p : Enh S B.T) where
  F : Stages ⥤ Over B.T.bar
  [continuous : F.IsWellOrderContinuous]
  start : stage B.eval ≅ F.obj ⊥
  next (j : Stages) : Leap B m (F.map (homOfLE (Order.le_succ j)))
  final : Cocone F
  colim : IsColimit final
  unit : final.pt ⟶ stage p
  free : Free unit.left
  gen : (start.hom ≫ final.ι.app ⊥ ≫ unit).left = key x

attribute [instance] Recipe.continuous

end Recipe

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
