module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs

/-! # Effectiveness for Betti cohomology

For a presented semialgebraic space `X`, cochains are represented via evaluation on
*semialgebraic* singular simplices. More precisely: no restriction is imposed on the actual
cochain. Rather, the algorithm representing it should expect as input a
singular simplex given by a semialgebraic formula (`esa`), and yield the
value of the cochain there. Similarly, chains use the sparse representation
of the free module, and are thus only representable if supported on
semialgebraic simplices.

Same convention for cells, via iterated function representations (query
with cell index, degree, then simplex). Cohomology uses the quotient
representation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open CategoryTheory Opposite Betti

/-- Quotient representation, via representatives which must be cocycles. -/
instance repCxH (X : Cx) (i : ℤ) [ERep (X.E i)] : ERep (X.H i) :=
  ⟨fun a => FIND x, X.Cycle x ∧ X.cl x = a⟩

instance repCellCochain {C : Type*} [Category* C] (A : Cell C)
    (P : Cᵒᵖ ⥤ Cx) (n : ℤ) [ERep A.ι] [∀ i q, ERep ((P.obj (op (A.X i))).E q)] :
    ERep (A.Cochain P n) :=
  .via Cell.Cochain.val

instance repCellCoh {C : Type*} [Category* C] (A : Cell C)
    (P : Cᵒᵖ ⥤ Cx) (n : ℤ) [ERep A.ι] [∀ i q, ERep ((P.obj (op (A.X i))).E q)] :
    ERep ((A.coh P).E n) :=
  repCellCochain A P n

instance repSSCochain (K : SSet.{0}) (B : Type) [AddCommGroup B] [ERep B] (i : ℤ)
    [ERep (SS.Gen K i)] : ERep ((SS.cochain B K).E i) :=
  (inferInstance : ERep (SS.Gen K i → B))

instance repFrameChain (F : Frame) (B : Type) [AddCommGroup B] [ERep B] (i : ℤ)
    [ERep (F.gen (-i))] : ERep ((F.chain B).E i) :=
  (inferInstance : ERep (F.gen (-i) →₀ B))

/-- Represent a singular simplex via a semialgebraic description. -/
instance repSingGen (X : Type) [TopologicalSpace X] [SACode X] :
    ∀ (q : ℤ), ERep (SS.Gen (sing X) q)
  | .ofNat n => ⟨fun (s : C(simplex n,X)) => esa s⟩
  | .negSucc _ => ⟨fun _ => idleE⟩

variable (X : Type) [TopologicalSpace X] [SACode X]
    {C : Type*} [Category* C] (A : Cell C) [ERep A.ι] (F : C ⥤ TopCat.{0})
    [∀ i, SACode (F.obj (A.X i))] (B : Type) [AddCommGroup B] [ERep B] (n : ℤ)

example : ERep (cohom B X n) := inferInstance
example : ERep (homology B X n) := inferInstance
example : ERep (A.HS F B n) := inferInstance

end OAI.NumberTheory.Transcendence.Effective
