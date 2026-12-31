module

public import OAI.NumberTheory.Langlands.LatticeModifications.Halcyon.Calm
public import OAI.NumberTheory.Langlands.LatticeModifications.At
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Lifting through one-sidedly available prices

Here we work assuming sealing and price deformation laws.
We want to promote direct-mode equivalence to full-mode equivalence
for a face change; not all target prices need be visible from the source!
Use `stay` to pull the missing target prices back (possibly *not*
as points of the source family). Now we can legitimately lift from
generators using Seal.

The key lemma `raise` doesn't say "direct". For ready scenes
and with continuity for the full target price family, all it needs
is the following:

* the target's growth factors through the map n whose invertibility we seek;
* source prices show through n;
* source growth factors through the first leg in the factorization
  of target growth;
* source growth is dense.

Modes in the first/third bullets can even differ.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Halcyon

open CategoryTheory DG Price

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Seal.Mode

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {A : Scene L} {B : Scene M}
    {a b : Seal.Mode}

/-- One-sided comparison of two sealed price families. -/
def Weather (n : (A.sec full).C ⟶ (B.sec full).C) :=
  ∀ z ∈ L.tube, ∃ w ∈ M.tube, ∃ r,
    n.Shows ((A.sec full).P.price z) ((B.sec full).P.price w) r

/-- Density up to iso, at some price. -/
def Nest (A : Scene L) (a : Seal.Mode) :=
  ∃ z ∈ L.tube, Mirror (C := (A.sec a).C.triCat) ((A.sec full).P.price z) (A.grow a full).h

private lemma Mirror.pre {X Y Z : DGCat.{0}} [Stable Z] [Stable Y] [Stable X]
    {P : Price Z.triCat} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Mirror (C := X.triCat) P (f ≫ g).h) :
    Mirror (C := Y.triCat) P g.h := by
  intro x ε εpos
  obtain ⟨z, ⟨u, ⟨i⟩⟩, cost⟩ := h x ε εpos
  exact ⟨z, ⟨f.obj u, ⟨(f.objComp g u).symm ≪≫ i⟩⟩, cost⟩

private lemma tube_poly (L : Lab ι) : IsPreconnected L.tube := by
  apply Convex.isPreconnected
  refine convex_iff_forall_pos.mpr ?_
  intro x hx y hy a b ha hb _
  change L.Pos (Lab.im _)
  rw [map_add, map_smul, map_smul]
  exact L.add (L.smul ha hx) (L.smul hb hy)

variable [SealLaw]
    {e : (A.sec a).C ⟶ (B.sec b).C}
    {v : (B.sec b).C ⟶ (A.sec full).C}
    {n : (A.sec full).C ⟶ (B.sec full).C}

/-- If prices pull back all the way, produce a section extending v. -/
private theorem split (h : B.Ready)
    (q : v ≫ n = B.grow b full)
    {p : (κ → ℂ) → Price (A.sec full).C.triCat}
    (hp : ∀ ⦃w⦄, w ∈ M.tube → full.Complete (p w))
    (showing : ∀ ⦃w⦄, w ∈ M.tube → n.Shows (p w) ((B.sec full).P.price w) 1) :
    ∃ r, r ≫ n = 𝟙 _ ∧ B.grow b full ≫ r = v := by
  let g := (B.gen b).post v.h
  have apex := h.grow (le_full b)
  rw [← q] at apex
  let gen : g.post n.h ≅ B.gen full :=
    (B.gen b).postIso (v.hComp n).symm ≪≫ apex.gen.some
  obtain ⟨r, right⟩ := h.split hp showing gen
  have ve : B.At b p g 1 v := by
    refine ⟨⟨Iso.refl _⟩, fun _ hw =>
      DMap.shows_of_trans (showing hw) ?_⟩
    rw [one_mul]
    exact apex.shows hw
  exact ⟨_, right, h.unique (fun _ hw => (hp hw).mono (le_full b))
    (h.restrict (le_full b) r) ve⟩

private theorem fix (h : A.Ready) (breeze : Weather n)
    (r : (B.sec full).C ⟶ (A.sec full).C)
    (right : r ≫ n = 𝟙 _)
    (fixed : A.grow a full ≫ n ≫ r = A.grow a full) :
    n ≫ r = 𝟙 _ := by
  have u := (h.grow (le_full a)).gen
  refine h.unique (fun _ hz => h.complete full hz)
    (g := A.gen full) (r := 1) ⟨⟨?_⟩, ?_⟩ (.refl ..)
  · exact Graph.Rep.isoPost u.some.symm _ ≪≫
      (A.gen a).postIso (((A.grow a full).hComp _).symm ≪≫
        eqToIso (congrArg DMap.h fixed)) ≪≫ u.some
  · intro z hz
    obtain ⟨w, _, s, shows⟩ := breeze z hz
    apply DMap.shows_of_trans shows
    rw [one_mul, Category.assoc, right, Category.comp_id]
    exact shows

variable [Price.Deformation]

theorem raise (src : A.Ready) (dst : B.Ready)
    (cont : ContinuousOn (B.sec full).P.price M.tube)
    (nest : Nest A a)
    (breeze : Weather n)
    (left : e ≫ v = A.grow a full)
    (right : v ≫ n = B.grow b full) :
    IsIso n := by
  -- Generate source-side pullbacks of all the missing prices.
  obtain ⟨z, hz, cover⟩ := nest
  obtain ⟨base, mem, factor, srcBase⟩ := breeze z hz
  let R := (A.sec full).P.price z
  have anchor : Rest R n.h ((B.sec full).P.price base) :=
    ⟨_, (src.complete full hz).price.scale srcBase.pos 0, srcBase.display,
      mapBounded_scale _ srcBase.pos 0⟩
  rw [← left] at cover
  have pull (w) (hw : w ∈ M.tube) : Rest R n.h ((B.sec full).P.price w) := by
    refine stay (P := (B.sec b).P.price)
      (Mirror.pre e v cover) v.exact (fun _ hu => ?_) cont (tube_poly M) mem hw anchor
    have grow := (dst.grow (le_full b)).shows hu
    rw [← right] at grow
    exact (DMap.shows_one.mp grow).of_iso (v.hComp n)
  let price (w) : Price (A.sec full).C.triCat :=
    open Classical in if hw : w ∈ M.tube then (pull w hw).choose else R
  have spec (w) (hw : w ∈ M.tube) :
      (price w).Complete ∧ n.Shows (price w) ((B.sec full).P.price w) 1 := by
    unfold price
    rw [dite_eq_left hw]
    have h := (pull w hw).choose_spec
    exact ⟨h.1, DMap.shows_one.mpr h.2.1⟩
  -- Solve first in the reverse direction, extending v.
  obtain ⟨r, sec, back⟩ := split dst right
    (fun w hw => full.complete (spec w hw).1) (fun w hw => (spec w hw).2)
  refine ⟨⟨r, fix src breeze r sec (a := a) ?_, sec⟩⟩
  rw [← left, Category.assoc, ← Category.assoc v, right, back]

theorem up (src : A.Ready) (dst : B.Ready)
    (cont : ContinuousOn (B.sec full).P.price M.tube)
    (nest : Nest A a)
    (breeze : Weather n)
    (comm : A.grow a full ≫ n = e ≫ B.grow b full)
    (iso : IsIso e) :
    IsIso n :=
  raise src dst cont nest breeze (e := e) (v := inv e ≫ A.grow a full)
    (by rw [IsIso.hom_inv_id_assoc])
    (by rw [Category.assoc, comm, IsIso.inv_hom_id_assoc])

end OAI.NumberTheory.Langlands.LatticeModifications.Halcyon
