module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tag
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian

/-! Climate to marker thermal at scale `1/√n`. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {S : Static} {C : Climate S} (h : C.Valid) (n : ℝ)

def spring : Thermal S where
  heat A t := C.thermal A (t / √n)
  rate := (1 / √n)^2
  rate_nonneg := sq_nonneg _
  gaussian A t := by
    rw [h.law_thermal]
    rw [div_pow, div_pow, one_pow]
    congr 2
    ring
  zero A := by rw [zero_div, h.thermal_zero]
  add A s t := by rw [add_div, h.thermal_add]
  gate g t := h.run_thermal_gate g _
  prod A B t := h.thermal_prod _ _ _
  ctrl p q e t ht :=
    h.tag_eq_hot (div_nonneg ht (Real.sqrt_nonneg n)) (by rw [e]; simp)

lemma spring_rate (hn : 0 ≤ n) : (spring h n).rate = 1/n :=
  show (1 / √n)^2 = _ by rw [div_pow,one_pow,Real.sq_sqrt hn]

variable {A D : Alphabet}

lemma spring_tag (p : Port A D) (t) : (spring h n).tag p t = C.tag p (t/√n) := by rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
