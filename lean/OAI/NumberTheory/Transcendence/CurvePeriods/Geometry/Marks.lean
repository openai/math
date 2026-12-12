module

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

/-! # Marked places

Finite sets of marked places containing all infinite places, for paper 6.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open OAI.NumberTheory.Transcendence.Arith NumberField

/-- A finite set of places containing all infinite ones. -/
structure Marks (K : Type) [Field K] [NumberField K] where
  finite : Finset (FinPlace K)

namespace Marks

variable {K : Type} [Field K] [NumberField K]
variable (S : Marks K)

instance : Membership (Place K) (Marks K) :=
  ⟨fun S v => match v with
   | .inf _ => True
   | .fin p => p ∈ S.finite⟩

@[simp] lemma mem_inf (v : InfinitePlace K) : Place.inf v ∈ S := trivial
@[simp] lemma mem_fin (p : FinPlace K) : Place.fin p ∈ S ↔ p ∈ S.finite := Iff.rfl

lemma mem_of_isInf {v : Place K} (h : v.IsInf) : v ∈ S := by
  cases v
  · simp
  · simp at h

instance : CoeSort (Marks K) (Type 0) := ⟨fun S => {v : Place K // v ∈ S}⟩

abbrev inf (v : InfinitePlace K) : S := ⟨Place.inf v, trivial⟩
abbrev fin (p : S.finite) : S := ⟨Place.fin p.val, p.prop⟩

@[simp] lemma inf_val (v : InfinitePlace K) : (S.inf v).val = Place.inf v := rfl
@[simp] lemma fin_val (p : S.finite) : (S.fin p).val = Place.fin p.val := rfl


/-- Define a dependent or ordinary function on marked places by
giving its infinite and finite components. -/
def elim {motive : S → Sort*}
    (arch : ∀ v, motive (S.inf v)) (nonarch : ∀ p, motive (S.fin p)) :
    (x : S) → motive x
  | ⟨.inf v, _⟩ => arch v
  | ⟨.fin p, hp⟩ => nonarch ⟨p,hp⟩

@[simp] lemma elim_inf {motive : S → Sort*}
    (a : ∀ v, motive (S.inf v)) (b : ∀ p, motive (S.fin p)) (v) :
    S.elim (motive := motive) a b (S.inf v) = a v := rfl

@[simp] lemma elim_fin {motive : S → Sort*}
    (a : ∀ v, motive (S.inf v)) (b : ∀ p, motive (S.fin p)) (p) :
    S.elim (motive := motive) a b (S.fin p) = b p := rfl

def equiv : InfinitePlace K ⊕ S.finite ≃ S where
  toFun := Sum.elim S.inf S.fin
  invFun := S.elim Sum.inl Sum.inr
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_|_, _⟩ <;> rfl

instance : Fintype S := Fintype.ofEquiv _ S.equiv

lemma sum {A : Type*} [AddCommMonoid A] (f : S → A) :
    (∑ v : S, f v) =
      (∑ v, f (S.inf v)) + ∑ p, f (S.fin p) := by
  rw [← Equiv.sum_comp S.equiv f, Fintype.sum_sum_type]
  rfl

lemma prod {A : Type*} [CommMonoid A] (f : S → A) :
    (∏ v : S, f v) =
      (∏ v, f (S.inf v)) * ∏ p, f (S.fin p) := by
  rw [← Equiv.prod_comp S.equiv f, Fintype.prod_sum_type]
  rfl

lemma finite_set : Set.Finite {v : Place K | v ∈ S} := by
  exact Set.finite_coe_iff.mp (inferInstanceAs (Finite S))

end Marks

/-! ## Ordinary height and joint property -/

variable {K : Type} [Field K] [NumberField K]

def supNormAt {d : Type} (v : Place K) (x : d → K) : ℝ :=
  ⨆ i, v.abv (x i)

/-- Absolute logarithmic projective height. The uses here are with
finite d. Natural logs throughout; divide by log 2 for heights in bits. -/
def projHt {d : Type} (x : d → K) : ℝ :=
  ∑ᶠ v : Place K, v.weight * Real.log (supNormAt v x)

/-- The coefficient fields at the marked places. -/
abbrev LocalCoeff (S : Marks K) :=
  ∀ v : S, IntermediateField K v.val.Completion

/-- Normalized product tested by the subspace property. -/
def testProduct {S : Marks K} {d : Type} [Fintype d]
    (M : ∀ v : S, Matrix d d v.val.Completion) (x : d → K) : ℝ :=
  ∏ v : S, ∏ i, (‖(M v).mulVec (fun j => algebraMap K _ (x j)) i‖ /
    supNormAt v.val x) ^ v.val.weight

/-- Joint subspace property (paper 6 def:joint). -/
def JointSubspace (S : Marks K) (E : LocalCoeff S) : Prop :=
  ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
  ∀ (M : ∀ v : S, Matrix d d v.val.Completion),
  (∀ v : S, LinearIndependent v.val.Completion (M v).row) → (∀ v i j, M v i j ∈ E v) →
  ∀ ε : ℝ, 0 < ε →
    ∃ U : Finset (Submodule K (d → K)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → K, x ≠ 0 →
        testProduct M x < Real.exp ((-(Fintype.card d + ε)) * projHt x) →
        ∃ W ∈ U, x ∈ W

/-- Escape from proper subspaces along a given filter. The nonzero
condition is kept separate. -/
def Escapes (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    {X : Type} (x : X → V) (l : Filter X) : Prop :=
  ∀ W : Submodule K V, W ≠ ⊤ → ∀ᶠ i in l, x i ∉ W

end OAI.NumberTheory.Transcendence.CurvePeriods
