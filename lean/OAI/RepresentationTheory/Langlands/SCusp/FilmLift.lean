module

public import OAI.RepresentationTheory.Langlands.SCusp.FilmInverse
public import OAI.RepresentationTheory.Langlands.SCusp.ResidueMatrix.GradedMatrix

/-!
# Realizable symbols = graded matrices
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type}

open ResidueMatrix

abbrev slot (w : n → ℝ) : n → UnitAddCircle := fun i => (w i : ℝ)

abbrev Ready {k : Type} [Field k] (w : n → ℝ) (t : ℝ) (a : M n k) :=
  Graded (slot w) t a

variable {w : n → ℝ} {t : ℝ} {i j : n} {A : M n K} {a : M n (resField K)}

lemma integral_iff :
    (∃ m : ℤ, cost w w t i j = m) ↔ slot w i - slot w j = t := by
  rw [eq_comm (a := _ - _), ← sub_eq_zero, sub_sub_eq_add_sub]
  unfold slot
  rw [← AddCircle.coe_add, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_one,cost, sub_add_eq_add_sub, eq_comm]

lemma Film.ready (h : Film w w t A a) : Ready w t a :=
  fun i j hn => integral_iff.mp ((h i j).grid hn)

lemma lift_ready (ha : Ready w t a) :
    ∃ A : M n K, Film w w t A a ∧ ∀ i j, a i j = 0 → A i j = 0 := by
  have h i j : ∃ x : K, Foil (cost w w t i j) x (a i j) ∧ (a i j = 0 → x = 0) := by
    by_cases hn : a i j = 0
    · rw [hn]; exact ⟨_,.zero,fun _ => rfl⟩
    · obtain ⟨m,e⟩ := integral_iff.mpr (ha _ _ hn)
      obtain ⟨x,hx⟩ := Foil.lift m (a i j)
      rw [e]
      exact ⟨x,hx,fun h => (hn h).elim⟩
  choose A h e using h
  exact ⟨Matrix.of A,h,e⟩

lemma lift_ready_unit [Fintype n] [DecidableEq n] (ha : Ready w t a) (hu : IsUnit a) :
    ∃ g : (M n K)ˣ, Film w w t g.val a := by
  obtain ⟨A,hA,-⟩ := lift_ready ha
  exact ⟨(hA.unit hu).unit,hA⟩

end OAI.RepresentationTheory.Langlands.SCusp
