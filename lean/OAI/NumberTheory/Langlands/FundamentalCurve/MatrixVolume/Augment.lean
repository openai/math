module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Frame

/-! Adding squares to probes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


def atop (y : ι → Mat n) (z : ℝ) : ι ⊕ Unit → Mat n :=
  Sum.elim y fun _ => z • 1

lemma Column.atop (h : Column A y) (z : ℝ) : Column A (atop y z) := by
  rintro (i|i)
  · exact h i
  · exact A.toSubmodule.smul_mem z A.one_mem

lemma sub_atop (ha : a ≠ 0) (D : Sq n ι) (x y) (t z : ℝ) :
    augment a D x t - sqr (atop y z) =
      augment a (D - sqr y) (x - z • y) (t - a*z^2) := by
  ext (i|i) (j|j) : 1
  · rfl
  all_goals simp [augment,attach,atop,sqr,diagVal,smul_smul]
  rw [← sub_smul]
  congr 1
  field_simp

lemma add_atop (ha : a ≠ 0) (D : Sq n ι) (x y) (t z : ℝ) :
    augment a D x t + sqr (atop y z) =
      augment a (D + sqr y) (x + z • y) (t + a*z^2) := by
  rw [← eq_sub_iff_add_eq, sub_atop ha]
  simp

lemma Column.sub (h : Column A x) (h' : Column A y) : Column A (x-y) :=
  fun i => A.sub_mem (h i) (h' i)

lemma Column.add (h : Column A x) (h' : Column A y) : Column A (x+y) :=
  fun i => A.add_mem (h i) (h' i)

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
