module

public import OAI.NumberTheory.Langlands.Harmonic.CohomUnary
public import OAI.NumberTheory.Langlands.HarmonicCoeff

/-!
# Agreement of the unary model with the graded Hilbert representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

/-- Including grade `d`. -/
def gradeIn : (d : Fin 3) → H.grade d →L[ℂ] H.unary
  | 0 => H.unary.unitL
  | 1 => H.q.form
  | 2 => H.q.last

/-- Projecting to grade `d`. -/
def gradeOut : (d : Fin 3) → H.unary →L[ℂ] H.grade d
  | 0 => H.q.aug
  | 1 => H.q.mid
  | 2 => H.q.top

lemma gradeIn_zero (x : ℂ) : H.gradeIn 0 x = x • (1:H.unary) := rfl
lemma gradeIn_one (v : H) : H.gradeIn 1 v = H.q.form v := rfl
lemma gradeIn_two (x : ℂ) : H.gradeIn 2 x = H.q.last x := rfl

lemma homog_gradeIn (d x) : H.unary.gr.Homog d.val (H.gradeIn d x) := by
  match d with
  | 0 => exact H.unary.homog_one.smul x
  | 1 => exact H.q.homog_form x
  | 2 => exact H.q.homog_last x

@[simp] lemma gradeOut_in (d x) : H.gradeOut d (H.gradeIn d x) = x := by
  match d with
  | 0 =>
    change H.q.aug ((show ℂ from x) • (1:H.unary)) = _
    simp
  | 1 | 2 => rfl

lemma gradeIn_out (d x) : H.gradeIn d (H.gradeOut d x) = H.unary.gr.proj d.val x := by
  rw [H.q.proj_eq]
  match d with
  | 0 | 1 | 2 => norm_num; rfl

@[simp] lemma norm_gradeIn (d x) : ‖H.gradeIn d x‖ = ‖x‖ := by
  match d with
  | 0 => exact H.q.norm_unitL x
  | 1 => exact H.q.norm_form x
  | 2 => exact H.q.norm_last x

/-- The unary piece with pull actions agrees isometrically with the harmonic grade. -/
def ofGrade (d : Fin 3) :
    H.grade d ≃ₗᵢ[ℂ] H.unary.gr.piece d.val where
  __ := ((H.gradeIn d).codRestrict _ (H.homog_gradeIn d)).toLinearMap
  invFun x := H.gradeOut d x
  left_inv := H.gradeOut_in d
  right_inv x := Subtype.ext
    ((H.gradeIn_out d _).trans (H.unary.gr.mem_piece.mp x.prop).proj_self)
  norm_map' := H.norm_gradeIn d

@[simp] lemma ofGrade_val (d x) : (H.ofGrade d x).val = H.gradeIn d x := rfl

lemma unaryPull_gradeIn (d z x) :
    H.unaryPull z (H.gradeIn d x) = H.gradeIn d ((H.grade d).ρ z⁻¹ x) := by
  match d with
  | 0 => rw [grade_zero_pull,gradeIn_zero, map_smul,map_one]
  | 1 => rw [grade_one_pull,gradeIn_one, gradeIn_one, unaryPull_form]
  | 2 =>
    rw [grade_two_pull, gradeIn_two, gradeIn_two, ← smul_ornt, map_smul, unaryPull_ornt,
      smul_smul,mul_comm]
    exact H.smul_ornt _

lemma gradeOut_unaryPull (d z x) :
    H.gradeOut d (H.unaryPull z x) = (H.grade d).ρ z⁻¹ (H.gradeOut d x) := by
  have hinj : Function.Injective (H.gradeIn d) :=
    Function.LeftInverse.injective (H.gradeOut_in d)
  apply hinj
  rw [← unaryPull_gradeIn,gradeIn_out,gradeIn_out,(H.unaryPull z).proj]

end OAI.NumberTheory.Langlands.Harmonic
