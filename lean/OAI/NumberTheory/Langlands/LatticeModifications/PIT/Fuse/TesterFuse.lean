module

public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.PiAbel

/-!
# Fusion: exact realization of a product

We often have families in abelian categories, merged in another via an exact
functor. For instance:

* powers followed by a sum;
* ultraproduct into the big through-fog category;
* ordinary exact functor (singleton).

So that operations can be specified literally in each component, and
also literally in the output category, we work via *seams*: an
isomorphism tying the specified output object to the fused object. There are
then compatible operations on seams.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {I : Type}

structure Fuse (C : I → Ac.{0}) [∀ i, Abel (C i)] (D : Ac.{0}) [Abel D] where
  af : AF (Ac.pi C) D
  exact : af.Exact

namespace Fuse

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] {D : Ac.{0}} [Abel D]
variable (F : Fuse C D)

/-- Packed family of subobjects. -/
def pack {X : ∀ i, C i} (S : ∀ i, Sb (X i)) : Sb (show Ac.pi C from X) :=
  (Ac.piMor (X := fun i => (S i).obj) (fun i => (S i).incl)).range

abbrev obj (X : ∀ i, C i) := F.af X

def map {X Y : ∀ i, C i} (f : ∀ i, Mor (X i) (Y i)) :
    Mor (F.obj X) (F.obj Y) :=
  F.af.map (Ac.piMor f)

def cut {X : ∀ i, C i} (S : ∀ i, Sb (X i)) : Sb (F.obj X) :=
  F.af.sub (pack S)

structure Seam (X : ∀ i, C i) (x : D) where
  iso : IsoA (F.obj X) x

def link (X : ∀ i, C i) : F.Seam X (F.obj X) := ⟨.refl _⟩

variable {F} {X Y : ∀ i, C i} {x y : D}

namespace Seam

def map (a : F.Seam X x) (b : F.Seam Y y) (f : ∀ i, Mor (X i) (Y i)) : Mor x y :=
  a.iso.inv ≫ₐ F.map f ≫ₐ b.iso.hom

def cut (a : F.Seam X x) (S : ∀ i, Sb (X i)) : Sb x :=
  a.iso.hom.push (F.cut S)

def Arrow (a : F.Seam X x) (b : F.Seam Y y) (f : ∀ i, Mor (X i) (Y i)) (g : Mor x y) :=
  a.map b f = g

def Cut (a : F.Seam X x) (S : ∀ i, Sb (X i)) (s : Sb x) :=
  a.cut S = s

def trans (a : F.Seam X x) (e : IsoA x y) : F.Seam X y := ⟨a.iso.trans e⟩

end Seam
end Fuse

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
