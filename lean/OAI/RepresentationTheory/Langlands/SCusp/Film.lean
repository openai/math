module

public import OAI.RepresentationTheory.Langlands.SCusp.Foil

/-!
# Weighted matrix symbols
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type}

abbrev M (n K : Type) := Matrix n n K

/-- Entry grade requested to raise weighted degree by t. -/
def cost (w z : n → ℝ) (t : ℝ) (i j : n) := t - w i + z j

/-- A matrix raises degree by at least t, with indicated degree-t symbol.
The input and output bases are independently weighted. -/
def Film (w z : n → ℝ) (t : ℝ) (A : M n K) (a : M n (resField K)) : Prop :=
  ∀ i j, Foil (cost w z t i j) (A i j) (a i j)

/-- Existence of a symbol. -/
def Clears (w z : n → ℝ) (t : ℝ) (A : M n K) : Prop :=
  ∃ a, Film w z t A a

variable {w z v : n → ℝ} {t s : ℝ} {A B : M n K} {a b : M n (resField K)}

lemma clears_iff : Clears w z t A ↔ ∀ i j, ‖A i j‖ ≤ radius K (cost w z t i j) := by
  refine ⟨fun ⟨a,h⟩ i j => (h i j).le, fun h => ?_⟩
  choose a ha using fun i j => Foil.exists_of_le (h i j)
  exact ⟨Matrix.of a, ha⟩

lemma stricter_iff : Film w z t A 0 ↔ ∀ i j, ‖A i j‖ < radius K (cost w z t i j) := by
  simp [Film,Foil.zero_symbol]

namespace Film

lemma unique (h : Film w z t A a) (k : Film w z t A b) : a = b :=
  Matrix.ext fun i j => (h i j).unique (k i j)

lemma zero : Film w z t (0 : M n K) 0 := fun _ _ => .zero

lemma add (h : Film w z t A a) (k : Film w z t B b) :
    Film w z t (A+B) (a+b) := fun i j => (h i j).add (k i j)

lemma neg (h : Film w z t A a) : Film w z t (-A) (-a) := fun i j => (h i j).neg

lemma sub (h : Film w z t A a) (k : Film w z t B b) :
    Film w z t (A-B) (a-b) := fun i j => (h i j).sub (k i j)

lemma clears (h : Film w z t A a) : Clears w z t A := ⟨a,h⟩

lemma drop (h : Film w z t A a) (hst : s < t) : Film w z s A 0 :=
  fun i j => (h i j).drop (by unfold cost; linarith)

section
variable [DecidableEq n]

lemma diagonal (x : n → K) (y : n → resField K)
    (h : ∀ i, Foil (cost w z t i i) (x i) (y i)) :
    Film w z t (Matrix.diagonal x) (Matrix.diagonal y) := by
  intro i j
  by_cases he : i = j
  · subst j; simpa using h i
  · rw [Matrix.diagonal_apply_ne _ he,Matrix.diagonal_apply_ne _ he]
    exact .zero

lemma one : Film w w 0 (1 : M n K) 1 :=
  diagonal (fun _ => 1) (fun _ => 1) fun i => by simp [cost]; exact .one

lemma single {i j} {x : K} {y} (h : Foil (cost w z t i j) x y) :
    Film w z t (Matrix.single i j x) (Matrix.single i j y) := by
  intro _ _
  simp only [Matrix.single_apply]
  split
  · rename_i e; rcases e with ⟨rfl,rfl⟩; exact h
  · exact .zero

end
variable [Fintype n]

lemma mul (h : Film w z t A a) (k : Film z v s B b) :
    Film w v (t+s) (A*B) (a*b) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Foil.sum _ fun l _ => by
    rw [show cost w v (t+s) i j = cost w z t i l + cost z v s l j by unfold cost; abel]
    exact (h i l).mul (k l j)

lemma trace (h : Film w w t A a) : Foil t A.trace a.trace :=
  Foil.sum _ (fun i _ => by simpa [cost] using h i i)

lemma det [DecidableEq n] (h : Film w w t A a) :
    Foil (Fintype.card n * t) A.det a.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  refine Foil.sum _ fun σ _ => ?_
  have hsign (i : ℤ) : Foil 0 (i : K) (i : resField K) := by
    simpa using Foil.at_zero (K := K) i
  have prod := Foil.prod Finset.univ fun i _ => h (σ i) i
  simpa [cost,Finset.sum_add_distrib,Finset.sum_sub_distrib, Equiv.sum_comp] using
    (hsign (Equiv.Perm.sign σ)).mul prod

end Film
end OAI.RepresentationTheory.Langlands.SCusp
