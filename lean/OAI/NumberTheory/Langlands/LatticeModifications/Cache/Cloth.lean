module
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner

/-!
# Comparing high rows

A cloth on a graph shows rows at each crossing of a graph vertex
and line point. We'll compare two cloths for sufficiently high
line points; cutoffs can depend on graph vertex.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG

variable {M : Type} {X W Z : DGCat.{0}} {G J : Graph} {T : Type} [SmallCategory T]

/-- No laws required. -/
structure Cloth (G : Graph) (T : Type) [SmallCategory T] (M : Type) (Z : DGCat.{0}) where
  row : G.Obj → T → Row M Z.Obj
  thread v : ∀ {x y}, (x ⟶ y) → ((row v x).src ⟶ (row v y).src)
  wire {v w} (e : G.edge v w) (x) : (row v x).src ⟶ (row w x).src

/-- Display through source and target. -/
abbrev Nick.sheet (a : Nick M X W) (g : G.Rep X.Obj)
    (p : T ⥤ W.Obj ⥤ Z.Obj) : Cloth G T M Z where
  row v x := (a.eval (g.obj v)).map (p.obj x)
  thread _ _ _ f := (p.map f).app _
  wire e x := (p.obj x).map (a.src.h.map (g.map e))

namespace Cloth
variable (d : Cloth G T M Z)

abbrev pre (u : J.Map G) : Cloth J T M Z where
  row v := d.row (u.obj v)
  thread v := d.thread (u.obj v)
  wire e := d.wire (u.map e)


abbrev post {Z' : DGCat.{0}} (F : Z.Obj ⥤ Z'.Obj) : Cloth G T M Z' where
  row v x := (d.row v x).map F
  thread v _ _ f := F.map (d.thread v f)
  wire e x := F.map (d.wire e x)

def Warm (s : Scanner Z) (l : Filter T) : Prop :=
  ∀ v, ∀ᶠ x in l, (d.row v x).Both s.Warm

def Fat [GeneralizedBooleanAlgebra M] (Ω : M) (s : Scanner Z) (l : Filter T) : Prop :=
  ∀ v, ∀ᶠ x in l, s.Fat Ω (d.row v x)

/-- Pointwise row isos natural through the source component.
Naturality in wires allowed to hold on per-edge tails.
-/
structure Patch (b : Cloth G T M Z) (l : Filter T) where
  ok : G.Obj → T → Prop
  high v : ∀ᶠ x in l, ok v x
  iso v x : ok v x → (d.row v x ≅ b.row v x)
  thread v {x y} (f : x ⟶ y) (h k) :
    d.thread v f ≫ (iso v y k).hom.src = (iso v x h).hom.src ≫ b.thread v f
  wire {v w} (e : G.edge v w) : ∀ᶠ x in l, ∀ h k,
    d.wire e x ≫ (iso w x k).hom.src = (iso v x h).hom.src ≫ b.wire e x



structure Overlap (a b : Cloth G T M Z) where
  iso v x : a.row v x ≅ b.row v x
  thread v {x y} (f : x ⟶ y) :
    a.thread v f ≫ (iso v y).hom.src = (iso v x).hom.src ≫ b.thread v f
  wire {v w} (e : G.edge v w) (x) :
    a.wire e x ≫ (iso w x).hom.src = (iso v x).hom.src ≫ b.wire e x

abbrev Equal (a b : Cloth G T M Z) := Nonempty (a.Overlap b)

end Cloth

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
