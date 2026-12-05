module

public import OAI.Yamabe.Manifolds.Bundle.Connection

namespace OAI

/-!
# Smooth families of connections: definitions

Parameters in an arbitrary smooth space; fixed bundle.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds.Bundle

variable {X T : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace T] [Space T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

/-- Joint regularity within a subset `s` of the *spatial* domain. -/
def ConnectionFamilyWithin (P : Bundle X G) (n : ℕ∞) (A : T → Connection X G) (s : Set X)
    (p : T) (x : X) : Prop :=
  (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionWithin n
    (fun z : T × X ↦ P.potentialWithin (P.frame x) (A z.1) s z.2) (Prod.snd ⁻¹' s) (p, x)

abbrev ConnectionFamilyAt (P : Bundle X G) (n : ℕ∞) (A : T → Connection X G) (p : T) (x : X) : Prop :=
  P.ConnectionFamilyWithin n A Set.univ p x

def ConnectionFamilyOn (P : Bundle X G) (n : ℕ∞) (A : T → Connection X G) (s : Set X) : Prop :=
  ∀ p, ∀ x ∈ s, P.ConnectionFamilyWithin n A s p x

def ConnectionFamily (P : Bundle X G) (n : ℕ∞) (A : T → Connection X G) : Prop :=
  ∀ p x, P.ConnectionFamilyAt n A p x

end Yamabe.Manifolds.Bundle

end

end

end OAI
