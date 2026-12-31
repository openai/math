module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Trim
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Homecoming

/-! # Cutting back seeds -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.Graph.Rep
open _root_.CategoryTheory

/-- Change indexing graph without touching vertex assignments. -/
theorem spanReframe {C : Type} [Category C] [Preadditive C]
    {G H : Graph} (Y : H.Rep C) (r : G.Obj → H.Obj)
    (map : ∀ {i j} (_ : G.edge i j), Y.obj (r i) ⟶ Y.obj (r j))
    (e : ∀ {i j} (a : G.edge i j), Y.Span (map a))
    {i j} {f : Y.obj (r i) ⟶ Y.obj (r j)}
    (h : Span (G := G) ⟨_,map⟩ f) : Y.Span f := by
  simpa using h.translate r (Y := Y) (fun _ => Iso.refl _) fun a => by simpa using e a

end OAI.NumberTheory.Langlands.DG.Graph.Rep


-- Control defeq costs for nested venues.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T)

variable (m : Seal.Mode)

abbrev oldGen : P.H.grove.graph.Rep (P.A.sec m).C.Obj := ⟨P.earned m,P.due m⟩

variable (q : Aglet I → Prop)

abbrev oldTrim : Graph :=
  ⟨(P.trim q).Obj,fun i j => P.Old i.val j.val⟩

abbrev oldTrimMap : Graph.Map (P.oldTrim q) P.H.grove.graph := ⟨Subtype.val,fun e => e⟩

theorem oldTrim_resolves
    (a : P.H.grove.Green (P.A.gen m)) (t : P.H.Patch q) :
    (P.oldGen m).Resolves (P.oldTrimMap q) := by
  have v := a.solvent
  have b : P.H.Plotter q P.H.guard (P.oldTrimMap q) :=
    ⟨v.toBasic,v.guard,⟨.of_forall fun _ _ _ _ _ => id⟩,
      Subtype.property,fun i h => ⟨⟨i,h⟩,rfl⟩,fun e _ => ⟨e,.refl _ _⟩⟩
  exact (v.shelters t b).resolves.post (Graph.Rep.atObj 0)

variable {m} {P} {e : P.Extension} (h : e.Accounted) (z' : P.Sibling m e)
include h

theorem new_edge {i j} (f : P.Edge i j) : (P.oldGen m).Span (z'.arrow f) := by
  obtain ⟨c,d,n,k,_,a⟩ := h.denom f
  obtain ⟨k',a'⟩ := z'.aligned f d n k a
  clear a k
  have x : (P.oldGen m).Span (P.due m d) := Graph.Rep.Span.edge (X := (P.oldGen m)) (i := j) (j := c) d
  have y : (P.oldGen m).Span (P.due m n) := Graph.Rep.Span.edge (X := (P.oldGen m)) (i := i) (j := c) n
  rw [← Category.comp_id (z'.arrow f),← IsIso.hom_inv_id (P.due m d),← Category.assoc,a']
  exact y.comp x.inverse


theorem trim_resolves [SealLaw] (w' : P.Family m)
    (a : P.H.grove.Green (P.A.gen m)) (t : P.H.Patch q) :
    z'.seeds.Resolves (P.trimMap q) := by
  have v := P.oldTrim_resolves m q a t
  constructor
  · intro i
    obtain ⟨j,z,b⟩ := v.cover i
    refine ⟨j,z,Graph.Rep.spanReframe (G := P.H.grove.graph)
      z'.seeds (fun x => x) (P.due m) ?_ b⟩
    intro i j f
    obtain ⟨g,r⟩ := h.enlarge f
    rw [← w'.old z' h f g r]
    exact Graph.Rep.Span.edge (X := z'.seeds) (i := i) (j := j) g
  · intro i j f b
    let Y := z'.seeds.pre (P.trimMap q)
    have k := v.full (i := i) (j := j)
      (Graph.Rep.spanReframe (G := P.seed) (P.oldGen m) (fun x => x)
        z'.arrow (new_edge h z') b)
    refine Graph.Rep.spanReframe (G := P.oldTrim q) Y (fun x => x)
      (fun g => P.due m g) ?_ k
    intro i j g
    obtain ⟨w,r⟩ := h.enlarge g
    rw [← w'.old z' h g w r]
    exact Graph.Rep.Span.edge (X := Y) (i := i) (j := j) w

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

