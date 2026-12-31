module

public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.GD.Roof
public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-!
# Nodes

A node is a presentation with a specified support for operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open _root_.CategoryTheory AG Space

structure Node (k : Type) [Field k] where
  space : Space k
  gd : GD space
  cap : Set space.Pt
  closed : IsClosed cap
  stable : gd.Stable cap

namespace Node
variable {k : Type} [Field k]
variable {X Y Z : Node k}

structure Map (X Y : Node k) where
  f : X.space ⟶ Y.space
  map : GD.Map X.gd Y.gd f
  sub : ptMap f ⁻¹' Y.cap ⊆ X.cap

namespace Map

def Strict (u : Map X Y) := ptMap u.f ⁻¹' Y.cap = X.cap
def Agrees (u v : Map X Y) := Nonempty (GD.Transform u.map v.map)

def refl (X : Node k) : Map X X :=
  ⟨𝟙 _,GD.refl _,fun _ h => by simpa using h⟩

def trans (u : Map X Y) (v : Map Y Z) : Map X Z :=
  ⟨u.f ≫ v.f,u.map.trans v.map,fun x h => u.sub (v.sub (by simpa using h))⟩

lemma strict_refl : (refl X).Strict := Set.ext fun _ => by simp [refl]

lemma Strict.trans {u : Map X Y} {v : Map Y Z} (h : u.Strict) (g : v.Strict) :
    (u.trans v).Strict := Set.ext fun _ => by
  unfold Strict at h g
  simp [Map.trans, ← h, ← g]

end Map


section
variable (X : Node k) {U : Space k} {f : U ⟶ X.space} {G : GD U}
    (u : GD.Map G X.gd f)

@[instance_reducible] def over : Node k :=
  ⟨U,G,ptMap f ⁻¹' X.cap,X.closed.preimage (continuous_ptMap f),X.stable.preimage u⟩

def fromOver : Map (X.over u) X := ⟨f,u,subset_rfl⟩

@[instance_reducible] def restrict (f : U ⟶ X.space) := X.over (X.gd.restrictMap f)

def fromRestrict (f : U ⟶ X.space) : Map (X.restrict f) X := X.fromOver _

end

structure Roof (X Y : Node k) where
  U : Space k
  src : U ⟶ X.space
  surj : ZarSurj src
  leg : Map (X.restrict src) Y

namespace Roof

variable (r : Roof X Y)

@[instance_reducible] def domain := X.restrict r.src
def forget : Map r.domain X := X.fromRestrict _

/-- Realization of the roof over a node map v. No uniqueness needed. -/
def Over (v : Map Z X) (w : Map Z Y) : Prop :=
  ∃ a : Map Z r.domain, (a.trans r.forget).Agrees v ∧ (a.trans r.leg).Agrees w

end Roof

def Map.roof (u : Map X Y) : Roof X Y where
  U := X.space
  src := 𝟙 _
  surj _ _ := .of_forall fun _ => ⟨_,rfl⟩
  leg := (X.fromRestrict _).trans u

def Roof.refl (X : Node k) : Roof X X := (Map.refl X).roof


/-- Tower with steps (no composition coherence required) -/
structure Tower (k : Type) [Field k] (A : Type) [Preorder A] where
  obj : A → Node k
  step {a b} : a ≤ b → Map (obj b) (obj a)
  strict {a b} (h : a ≤ b) : (step h).Strict

end Node
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
