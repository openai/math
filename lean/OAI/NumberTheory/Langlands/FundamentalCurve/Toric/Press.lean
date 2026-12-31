module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Register

/-!
# Registers and recodings for finite words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg

/-- Positive-arity part of symmetric monoidal realization of permutations. -/
structure Press (R : Arith) [NeutralTensor R] where
  page (A : Type) [Finite A] [Nonempty A] : Reg R
  rank A [Finite A] [Nonempty A] : (page A).b.rank = 1
  via {A B} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (e : A ≃ B) :
    Link (page A) (page B)
  stitch (A B) [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Link (page A ⊗ᵣ page B) (page (A×B))
  refl A [Finite A] [Nonempty A] : via (.refl A) = Link.refl _
  trans {A B C} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C]
    (e : A ≃ B) (f : B ≃ C) : via (e.trans f) = via e ≫ᵢ via f
  tensor {A B C D} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] [Finite D] [Nonempty D] (e : A ≃ B) (f : C ≃ D) :
    stitch .. ≫ᵢ via (e.prodCongr f) = via e ⊗ᵢ via f ≫ᵢ stitch ..
  comm A B [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    stitch .. ≫ᵢ via (.prodComm A B) = braid .. ≫ᵢ stitch ..
  assoc A B C [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C] :
    (stitch ..).after _ ≫ᵢ stitch .. ≫ᵢ via (.prodAssoc A B C) =
      Link.assoc .. ≫ᵢ (stitch ..).before _ ≫ᵢ stitch ..

variable {R : Arith} [NeutralTensor R] {T : Press R}
variable {A B C D : Type} {X Y Z W : Reg R}

/-- Encoding any register by a finite nonempty word. -/
structure Leaf (T : Press R) (A : Type) (X : Reg R) where
  [fin : Finite A]
  [ne : Nonempty A]
  into : Link X (T.page A)

def Press.leaf (T : Press R) (A : Type) [Finite A] [Nonempty A] : Leaf T A (T.page A) :=
  ⟨.refl _⟩

namespace Leaf
variable (p : Leaf T A X) (q : Leaf T B Y)

include p in
lemma rank : X.b.rank = 1 := by
  let := p.fin; let := p.ne
  exact p.into.rank.trans (T.rank A)

def go (e : A ≃ B) : Link X Y :=
  letI := p.fin; letI := p.ne; letI := q.fin; letI := q.ne
  p.into ≫ᵢ T.via e ≫ᵢ q.into.symm

def prod : Leaf T (A × B) (X ⊗ᵣ Y) :=
  letI := p.fin; letI := p.ne; letI := q.fin; letI := q.ne
  ⟨p.into ⊗ᵢ q.into ≫ᵢ T.stitch ..⟩

end Leaf
namespace Reg
scoped infixr:80 " ⊗ₚ " => Leaf.prod
end Reg
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
