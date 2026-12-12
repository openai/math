module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Orbit space

Standard Mathlib orbit quotient with the quotient topology. We give it a wrapper
type to supply instances, in particular the Borel structure without needing to show
that the coinduced measurable space will agree.
Pre-existing auxiliary actions commuting with the given one induce actions on
`OrbitSpace`. As usual beware specializing the acting type to one like `PUnit`
with universal-action instances: this can give non-definitional diamonds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs

open Function Topology

/-- Wrapper around `MulAction.orbitRel.Quotient`. -/
structure OrbitSpace (Γ X : Type*) [Group Γ] [MulAction Γ X] where
  ofQuot ::
  toQuot : MulAction.orbitRel.Quotient Γ X

namespace OrbitSpace

variable {Γ X Y U V : Type*} [Group Γ] [MulAction Γ X]

def equivQuot : OrbitSpace Γ X ≃ MulAction.orbitRel.Quotient Γ X :=
  ⟨toQuot, ofQuot, fun _ => rfl, fun _ => rfl⟩

variable (Γ) in
/-- Projection onto the orbit space. -/
def mk (x : X) : OrbitSpace Γ X := ofQuot (Quotient.mk'' x)

lemma mk_eq_mk {x y : X} : mk Γ x = mk Γ y ↔ ∃ γ : Γ, γ • x = y := by
  rw [eq_comm, ← equivQuot.injective.eq_iff]
  exact Quotient.eq''

@[simp] lemma mk_smul (γ : Γ) (x : X) : mk Γ (γ • x) = mk Γ x :=
  (mk_eq_mk.mpr ⟨γ, rfl⟩).symm

lemma surjective_mk : Surjective (mk Γ : X → _) :=
  equivQuot.symm.surjective.comp Quotient.mk''_surjective

@[elab_as_elim] lemma inductionOn {P : OrbitSpace Γ X → Prop}
    (x : OrbitSpace Γ X) (h : ∀ y : X, P (mk Γ y)) : P x :=
  surjective_mk.forall.mpr h x

/-- Descend an invariant function. -/
def lift (f : X → Y) (hf : ∀ γ : Γ, ∀ x, f (γ • x) = f x) : OrbitSpace Γ X → Y :=
  Quotient.lift f (by rintro _ b ⟨g, rfl⟩; exact hf g b) ∘ toQuot

@[simp]
lemma lift_mk (f : X → Y) (hf : ∀ γ : Γ, ∀ x, f (γ • x) = f x) (x : X) :
    lift f hf (mk Γ x) = f x := rfl

section mul

variable [SMul U X] [SMulCommClass Γ U X]

instance : SMul U (OrbitSpace Γ X) where
  smul u := lift (fun x => mk Γ (u • x))
    (by intro γ x; rw [← smul_comm, mk_smul])

@[simp] lemma smul_mk (u : U) (x : X) : u • mk Γ x = mk Γ (u • x) := rfl

instance [SMul V X] [SMulCommClass Γ V X] [SMulCommClass U V X] :
    SMulCommClass U V (OrbitSpace Γ X) := by
  constructor
  intro u v z
  induction z using OrbitSpace.inductionOn with
  | h x => simp [smul_comm u v]

end mul

instance [Monoid U] [MulAction U X] [SMulCommClass Γ U X] :
    MulAction U (OrbitSpace Γ X) where
  one_smul := surjective_mk.forall.mpr fun x => by simp
  mul_smul u v := surjective_mk.forall.mpr fun x => by simp [mul_smul]

variable [TopologicalSpace X]

instance : TopologicalSpace (OrbitSpace Γ X) := .coinduced (mk Γ) inferInstance

instance : MeasurableSpace (OrbitSpace Γ X) := borel _

instance : BorelSpace (OrbitSpace Γ X) := ⟨rfl⟩

lemma isQuotientMap_mk : IsQuotientMap (mk Γ : X → _) := ⟨⟨rfl⟩, surjective_mk⟩

@[fun_prop]
lemma continuous_mk : Continuous (mk Γ : X → _) := isQuotientMap_mk.continuous

lemma continuous_lift [TopologicalSpace Y] {f : X → Y} (h : Continuous f)
    (hf : ∀ γ : Γ, ∀ x, f (γ • x) = f x) : Continuous (lift f hf) :=
  isQuotientMap_mk.continuous_iff.mpr h

def homeoQuot : OrbitSpace Γ X ≃ₜ MulAction.orbitRel.Quotient Γ X :=
  equivQuot.toHomeomorph fun _ => Iff.rfl

variable [ContinuousConstSMul Γ X]

lemma isOpenQuotientMap_mk : IsOpenQuotientMap (mk Γ : X → _) :=
  homeoQuot.symm.isOpenQuotientMap.comp MulAction.isOpenQuotientMap_quotientMk

lemma isOpenMap_mk : IsOpenMap (mk Γ : X → _) := isOpenQuotientMap_mk.isOpenMap

instance [SecondCountableTopology X] : SecondCountableTopology (OrbitSpace Γ X) := by
  have : SecondCountableTopology (MulAction.orbitRel.Quotient Γ X) :=
    ContinuousConstSMul.secondCountableTopology
  exact homeoQuot.secondCountableTopology

instance [LocallyCompactSpace X] : LocallyCompactSpace (OrbitSpace Γ X) :=
  isOpenQuotientMap_mk.locallyCompactSpace

instance [LocallyCompactSpace X] [T2Space X] [ProperlyDiscontinuousSMul Γ X] :
    T2Space (OrbitSpace Γ X) := homeoQuot.symm.t2Space

instance [TopologicalSpace U] [SMul U X] [SMulCommClass Γ U X] [ContinuousSMul U X] :
    ContinuousSMul U (OrbitSpace Γ X) where
  continuous_smul :=
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).isQuotientMap.continuous_iff.mpr
      (continuous_mk.comp continuous_smul)

end OrbitSpace

end OAI.NumberTheory.Transcendence.Arcs
