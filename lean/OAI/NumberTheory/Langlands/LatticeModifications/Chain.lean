module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatEdge
public import OAI.NumberTheory.Langlands.LatticeModifications.Path.Basic

/-! # Space of lattice chains -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {u v w : List (Step n E)} {X : Space k}

variable (p) in
/-- A chain of lattices (one tuple per vertex). -/
abbrev Chain (w : List (Step n E)) (R : Type) [CommRing R] :=
  Path (Lats.Edge (p := p) (R := R)) w

variable (p k) in
/-- Space of chains of lattices. -/
def chain (w : List (Step n E)) : Space k where
  obj A := Path (latSpace.Edge (p := p) (A := A)) w
  map φ x := x.map ((latSpace p k n E).map φ) (fun _ _ _ => latSpace.mapEdge φ)
  map_id _ := Path.ext fun _ => (latSpace p k n E).map_id _
  map_comp φ ψ _ := Path.ext fun _ => (latSpace p k n E).map_comp φ ψ _

/-- The point represented by a chain. -/
def Chain.pt [PerfectRing A p] (x : Chain p w A) : chain p k w A :=
  x.map Lats.pt (fun _ _ _ => Lats.Edge.pt)

namespace chain

lemma ext {x y : chain p k w A} (h : ∀ i, x.v i = y.v i) : x = y :=
  Path.ext h

@[simp] lemma map_v (φ : A ⟶ B) (x : chain p k w A) (i : ℕ) :
    ((chain p k w).map φ x).v i = (latSpace p k n E).map φ (x.v i) := rfl


@[simp] lemma map_src (φ : A ⟶ B) (x : chain p k w A) :
    ((chain p k w).map φ x).src = (latSpace p k n E).map φ x.src := rfl

@[simp] lemma map_tgt (φ : A ⟶ B) (x : chain p k w A) :
    ((chain p k w).map φ x).tgt = (latSpace p k n E).map φ x.tgt := rfl

variable (p k w) in
/-- Projection to the starting vertex. -/
@[simps]
def src : chain p k w ⟶ latSpace p k n E where
  app x := x.src
  naturality _ _ := rfl

variable (p k w) in
/-- Projection to the last vertex. -/
@[simps]
def tgt : chain p k w ⟶ latSpace p k n E where
  app x := x.tgt
  naturality _ _ := rfl

variable (p k w) in
/-- Projection to any vertex. -/
@[simps]
def vertex (i : ℕ) : chain p k w ⟶ latSpace p k n E where
  app x := x.v i
  naturality _ _ := rfl

@[simp] lemma vertex_zero : vertex p k w 0 = src p k w :=
  Space.hom_ext fun _ x => x.v_zero

@[simp] lemma vertex_length : vertex p k w w.length = tgt p k w :=
  Space.hom_ext fun _ x => x.v_length

lemma vertex_last (i : ℕ) (h : w.length ≤ i) : vertex p k w i = tgt p k w :=
  Space.hom_ext fun _ x => x.v_last i h

lemma hom_ext {f g : X ⟶ chain p k w} (h : ∀ i, f ≫ vertex p k w i = g ≫ vertex p k w i) :
    f = g :=
  Space.hom_ext fun _ x => ext fun i => congrArg (·.app x) (h i)

lemma hom_ext_of_le {f g : X ⟶ chain p k w}
    (h : ∀ i ≤ w.length, f ≫ vertex p k w i = g ≫ vertex p k w i) : f = g :=
  Space.hom_ext fun _ x => Path.ext_of_le fun i hi => congrArg (·.app x) (h i hi)

end chain

namespace Chain

variable [PerfectRing A p]

@[simp] lemma pt_src (x : Chain p w A) : x.pt.src = x.src.pt := rfl

@[simp] lemma pt_tgt (x : Chain p w A) : x.pt.tgt = x.tgt.pt := rfl

@[simp] lemma pt_v (x : Chain p w A) (i : ℕ) : x.pt.v i = (x.v i).pt := rfl

end Chain
end OAI.NumberTheory.Langlands.LatticeModifications
