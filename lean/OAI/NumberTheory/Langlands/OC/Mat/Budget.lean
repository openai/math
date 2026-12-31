module

public import OAI.NumberTheory.Langlands.OC.Mat
public import OAI.NumberTheory.Langlands.OC.Divisor

/-!
# Divisorial budgets for matrices

For Paper 1 Definition `amb:ordinary`, item 4.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


variable {s : Scale} {F : LField} {X Y : Space s}

namespace Mat

/-- Strong bound with respect to a specific family. -/
@[expose] def Fits (M : Mat X Y F) (d : Divisor.Raw s F) : Prop :=
  ∀ᶠ i in s.U, ∀ (v : Place F) y x,
    v.abv (M i y x) ≤ Real.exp (d i v * s.K i)

/-- The divisor is a budget for the matrix. Includes the grade condition. -/
structure Budget (M : Mat X Y F) (m : Divisor s F) : Prop where
  grade : X.grade = Y.grade
  witness : ∃ d, m.Rep d ∧ M.Fits d

/-- Existence of a budget. Equivalently, the positive parts of the log maxima
have bounded weighted ℓ¹ norm (plus grade condition). -/
@[expose] def Admissible (M : Mat X Y F) : Prop :=
  ∃ m, M.Budget m

lemma Budget.admissible {M : Mat X Y F} {m : Divisor s F} (h : M.Budget m) :
    M.Admissible := ⟨_, h⟩

lemma Admissible.grade {M : Mat X Y F} (h : M.Admissible) : X.grade = Y.grade := by
  obtain ⟨_,hm⟩ := h
  exact hm.grade

/-- Maximum of entry sizes (and zero, to handle empty basis). -/
@[expose] def size (M : Mat X Y F) (i : s.ι) (v : Place F) : ℝ :=
  sSup (insert 0 <| Set.range fun t : Y.basis i × X.basis i ↦ v.abv (M i t.1 t.2))

/-- Logarithmic maxima. Uses `Real.log 0 = 0`. -/
@[expose] def logSize (M : Mat X Y F) : Divisor.Raw s F :=
  fun i v ↦ Real.log (M.size i v) / s.K i

/-- The divisor of an admissible matrix. Zero for a matrix vanishing along
the ultrafilter. -/
@[expose] def divisor (M : Mat X Y F) : Divisor s F :=
  Divisor.of M.logSize

end Mat

end OAI.NumberTheory.Langlands.OC
