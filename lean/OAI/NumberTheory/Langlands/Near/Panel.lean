module

public import OAI.NumberTheory.Langlands.NearDisc.NearCore
public import OAI.Analysis.Langlands.MNA.NA

/-!
# Matrix maps and membership
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open Analysis.Langlands

open NearDisc
open scoped MNA

variable {n : ℕ}

section
variable {A B : Type} [Ring A] [Ring B]

lemma map_smulRing (f : A →+* B) (a : A) (M : Mat n A) :
    f.mapMatrix (a • M) = f a • f.mapMatrix M :=
  Matrix.ext fun i j => map_mul f a (M i j)

lemma map_smulAlg {K : Type} [CommSemiring K] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (a : A) (M : Mat n A) :
    f.mapMatrix (a • M) = f a • f.mapMatrix M :=
  map_smulRing f.toRingHom a M

end

section
variable {K : Type} [CommSemiring K]

/-- Pour a scalar matrix into any algebra. -/
def pour (A : Type) [Semiring A] [Algebra K A] : Mat n K →ₐ[K] Mat n A :=
  (Algebra.ofId K A).mapMatrix

variable {A B : Type} [Semiring A] [Semiring B] [Algebra K A] [Algebra K B]

@[simp]
lemma pour_apply (M : Mat n K) (i j) : pour A M i j = algebraMap K A (M i j) := rfl

lemma pour_map (f : A →ₐ[K] B) (M : Mat n K) :
    f.mapMatrix (pour A M) = pour B M :=
  Matrix.ext fun _ _ => f.commutes _

lemma pour_pour (C : Type) [CommSemiring C] [Algebra K C] [Algebra C A] [IsScalarTower K C A]
    (M : Mat n K) : pour A (pour C M) = pour A M :=
  Matrix.ext fun i j => (IsScalarTower.algebraMap_apply K C A (M i j)).symm

end

section
variable {A : Type} [Ring A] [TopologicalSpace A]

lemma closed_all {X : Type*} [TopologicalSpace X] {ι : Sort*} {P : ι → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma closed_entries (S : Subring A) (h : IsClosed (S : Set A)) :
    IsClosed (S.matrix (n := Fin n) : Set (Mat n A)) := by
  change IsClosed {x : Mat n A | ∀ i j, x i j ∈ S}
  exact closed_all fun i => closed_all fun j =>
    h.preimage (continuous_apply_apply i j)

end

variable {E : Type} [NormedRing E]

lemma mat_one (h : ‖(1:E)‖ ≤ 1) : ‖(1 : Mat n E)‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  rw [Matrix.one_apply]
  split
  · exact h
  · simp

lemma pour_le {K : Type} [NormedCommRing K] [Algebra K E] [IsBoundedSMul K E]
    [NormOneClass E] (M : Mat n K) : ‖pour E M‖ ≤ ‖M‖ :=
  MNA.norm_map_le _ (fun x => by
    change ‖algebraMap K E x‖ ≤ _
    rw [Algebra.algebraMap_eq_smul_one]
    exact (norm_smul_le ..).trans_eq (by rw [norm_one,mul_one]))

end OAI.NumberTheory.Langlands.Near
