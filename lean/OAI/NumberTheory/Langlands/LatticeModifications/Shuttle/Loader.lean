module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hinge
public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.DG.Presented

/-!
# Enhancing the realization of raw cells in a graph representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

open DG

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {C : Type} [Category.{0} C] {D E : DGCat.{0}}

abbrev index (a : Raw H v) : H.grove.V :=
  ⟨a.grain,a.grown⟩

def caught (H : Hedge M) (v : Viewer M) : H.grove.graph.Rep (Raw H v) where
  obj i := ⟨i.val,i.property⟩
  map e := catchEdge _ _ e

def plate (v : Viewer M) (x : H.grove.graph.Rep C) : Etch H v H.Grown C where
  obj a := x.obj (index a)
  edge a b := @x.map (index a) (index b)

lemma plateFits {B : Type} [Category.{0} B]
    {x : H.grove.graph.Rep C} {k : C ⥤ B} {F : Raw H v ⥤ B}
    (e : x.post k ≅ (caught H v).post F) :
    (plate v x).Fits k F (fun a => Graph.Rep.isoAt e (index a)) :=
  fun a b => @e.hom.naturality (index a) (index b)

lemma catch_iso [Preadditive C] (h : Hinged H v) {F G : Raw H v ⥤ C}
    [F.Additive] [G.Additive] (e : (caught H v).post F ≅ (caught H v).post G) :
    Nonempty (F ≅ G) :=
  ⟨NatIso.ofComponents (fun a => Graph.Rep.isoAt e (index a))
    (fun {a b} f => by apply h.naturality; exact @e.hom.naturality (index a) (index b))⟩

def ReadsRaw (x : H.grove.graph.Rep D.Obj) (j : Enh (cpx (Raw H v)) D) : Prop :=
  Nonempty ((caught H v).post (cpx.ι _ ⋙ j.h) ≅ x)

namespace ReadsRaw

variable {x : H.grove.graph.Rep D.Obj} {j k : Enh (cpx (Raw H v)) D}

lemma comp_sketch {G : Graph} (α : Enh D E) (z : Diag G.shape D) :
    (α.comp z).sketch = z.sketch.post α.h := by
  unfold DGCat.Obj.sketch Graph.Rep.post
  simp only [DGCat.Obj.comp_arm]
  rfl

lemma diag {g : Diag H.grove.graph.shape D} (r : ReadsRaw g.sketch j) :
    Nonempty (j.comp ((caught H v).post (cpx.ι _)).diag ≅ g) := by
  apply sketch_iso.mpr
  rw [comp_sketch, Graph.Rep.sketch_diag]
  exact r

lemma post (r : ReadsRaw x j) {y : H.grove.graph.Rep E.Obj} {α : Enh D E}
    (e : x.post α.h ≅ y) : ReadsRaw y (α.comp j) := by
  unfold ReadsRaw
  rw [DGCat.Obj.comp_h]
  exact ⟨Graph.Rep.isoPost r.some α.h ≪≫ e⟩

variable [MoritaLaw] [Stable D] (h : Hinged H v)
  (n : ∀ a b, D.NoNeg (x.obj a) (x.obj b))

include h n

lemma exists_read (p : Etch.Verified.{0,0,0,0} (plate v x)) :
    ∃ j : Enh (cpx (Raw H v)) D, ReadsRaw x j := by
  obtain ⟨j,e⟩ := cpx.enhance (p.functor h) (fun a b => n (index a) (index b))
  use j
  unfold ReadsRaw
  rw [e]
  refine ⟨Graph.Rep.isoMk (fun _ => Iso.refl _) (fun {a b} g => ?_)⟩
  let q := (((caught H v).post (p.functor h)).map g)
  have m : q = x.map g := p.map_catch h (a := (caught H v).obj a) (b := (caught H v).obj b) g
  exact (Category.comp_id q).trans (m.trans (Category.id_comp (x.map g)).symm)

lemma unique (r : ReadsRaw x j) (s : ReadsRaw x k) : Nonempty (j ≅ k) :=
  ((cpx.control D).lift_iso (fun a b => (n (index a) (index b)).of_iso
    (Graph.Rep.isoAt r.some.symm (index a)) (Graph.Rep.isoAt s.some.symm (index b)))
    (catch_iso h (r.some ≪≫ s.some.symm)).some).nonempty

end ReadsRaw

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
