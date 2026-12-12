module

public import OAI.NumberTheory.Transcendence.Exponential.Heights.ShiftSpec
public import OAI.NumberTheory.Transcendence.Exponential.CM.End

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Heights

open CategoryTheory AlgebraicGeometry AGp
open scoped TensorProduct

variable {A B : AGp (Sp qbar)}

/-- Has positive dimension and no proper positive-dimensional abelian
subvariety. -/
structure SimpleAV (A : AGp (Sp qbar)) : Prop where
  av : A.AbVar
  pos : 0 < A.dim
  full {B : AGp (Sp qbar)} : B.AbVar → 0 < B.dim → ∀ i : B ⟶ A,
    IsClosedImmersion i.alg.hom → IsIso i.alg.hom

/-- Isogeny: finite surjective hom. -/
def Isogeny (f : A ⟶ B) : Prop := IsFinite f.alg.hom ∧ Surjective f.alg.hom

def Isogenous (A B : AGp (Sp qbar)) : Prop := ∃ f : A ⟶ B, Isogeny f

variable (A)

def endPt : A.End →+* Module.End ℤ A.ratPt where
  toFun f := (f.pt _).toIntLinearMap
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Points up to torsion (written using base-change order). -/
abbrev PointSpace := ℚ ⊗[ℤ] A.ratPt

def endPtQ : A.EndQ →ₐ[ℚ] Module.End ℚ (PointSpace A) :=
  AlgHom.liftEquiv ℤ ℚ _ _ <|
    (Module.End.baseChangeHom ℤ ℚ _).comp (endPt A).toIntAlgHom

namespace PointSpace

/-- Left action of the endomorphism algebra. -/
scoped instance instModule : Module A.EndQ (PointSpace A) :=
  Module.compHom _ (endPtQ A).toRingHom

variable {A}

lemma smul_mk (r : ℚ) (f : A.End) (s : ℚ) (a : A.ratPt) :
    (r ⊗ₜ[ℤ] f) • (s ⊗ₜ[ℤ] a) = (r*s) ⊗ₜ[ℤ] f.pt _ a := rfl

end PointSpace

open PointSpace

def IsPointBasis {ι : Type*} (a : ι → A.ratPt) : Prop :=
  ∃ b : Module.Basis ι A.EndQ (PointSpace A), ∀ i, b i = 1 ⊗ₜ a i

/-- Corroboration for the simple point hypotheses. -/
structure PointBacking : Prop where
  isogeny {A B : _} (h : SimpleAV A) (k : SimpleAV B) (f : A ⟶ B) :
    Isogeny f ↔ f ≠ 0
  equivalence : Equivalence
    (fun A B : {A // SimpleAV A} => Isogenous A.val B.val)
  representatives : ∃ (I : Type) (A : I → AGp (Sp qbar)), (∀ i, SimpleAV (A i)) ∧
    ∀ B, SimpleAV B → ∃! i, Isogenous B (A i)
  division {A : _} (h : SimpleAV A) :
    Nontrivial A.EndQ ∧ ∀ x : A.EndQ, x ≠ 0 → IsUnit x
  represent {A : _} (h : SimpleAV A) (x : PointSpace A) : ∃ a, (1 : ℚ) ⊗ₜ[ℤ] a = x
  points {A : _} (h : SimpleAV A) : ∃ (J : Type) (a : J → A.ratPt), IsPointBasis A a
  independent {I : Type} {A : I → AGp (Sp qbar)} (h : ∀ i, SimpleAV (A i))
    (sep : Pairwise (fun i j => ¬ Isogenous (A i) (A j)))
    {J : I → Type} {a : ∀ i, J i → (A i).ratPt}
    (ha : ∀ i, IsPointBasis (A i) (a i)) :
    Independent (fun p : Σ i, J i => A p.1) (fun p => a p.1 p.2)

end OAI.NumberTheory.Transcendence.Exponential.Heights
