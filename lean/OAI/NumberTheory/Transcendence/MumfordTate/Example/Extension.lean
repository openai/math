module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Shape
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Triangular
import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Align
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Checking the two-step extension and filtrations in the logarithms system
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open Groups MixedTate Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] (logs : ι → ℂ)

variable (ι)

omit [DecidableEq ι] [Fintype ι] in
lemma inc_rat : IsRationalPoint ℚ (inc ι) := by
  rw [isRationalPoint_matrix_iff]
  rintro (_|i) j σ _ <;> simp [inc]

omit [Fintype ι] in
lemma proj_rat : IsRationalPoint ℚ (proj ι) := by
  rw [isRationalPoint_matrix_iff]
  intro i j σ _
  simp [proj]

omit [DecidableEq ι] [Fintype ι] in
lemma mulVec_inc (x : Unit → ℂ) (i) :
    (inc ι *ᵥ x) i = i.elim (x ()) (fun _ => 0) := by
  cases i <;> simp [mulVec, dotProduct, inc]

lemma mulVec_proj (x) (i) : (proj ι *ᵥ x) i = x (some i) := by
  simp [mulVec, dotProduct, proj]

omit [DecidableEq ι] [Fintype ι] in
lemma inc_inj : Function.Injective (inc ι).mulVec := by
  intro x y h
  ext ⟨⟩
  simpa [mulVec_inc] using congrFun h none

lemma proj_surj : Function.Surjective (proj ι).mulVec := by
  intro x
  refine ⟨fun i => i.elim 0 x, funext fun j => ?_⟩
  rw [mulVec_proj]
  rfl

omit [DecidableEq ι] [Fintype ι] in
lemma range_inc (y) :
    y ∈ Set.range (inc ι).mulVec ↔ ∀ j, y (some j) = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ j; exact mulVec_inc ι x (some j)
  · intro h
    refine ⟨fun _ => y none, ?_⟩
    ext i
    rw [mulVec_inc]
    cases i <;> simp [h]

lemma extension_exact :
    Function.Exact (inc ι).mulVec (proj ι).mulVec := by
  intro y
  rw [range_inc]
  simp [funext_iff, mulVec_proj]

variable {ι}

lemma element_inc (g : GL Unit ℂ) (b : ι → ℂ) :
    inc ι * g.val = (element (gl1 g) b).val * inc ι := by
  apply Matrix.ext
  rintro (_|i) ⟨⟩ <;>
    simp [element_val, mul_apply, Fintype.sum_option, inc, gl1_val]

lemma proj_element (a : ℂˣ) (b : ι → ℂ) :
    proj ι * (element a b).val = (1 : Matrix ι ι ℂ) * proj ι := by
  rw [Matrix.one_mul]
  ext i j
  simp [element_val, mul_apply, proj]

lemma inc_dR : hTate.dR (system logs) (inc ι) = inc ι := by
  rw [RSys.dR_eq_iff, system_P, ← gl1_hTate_P]
  exact element_inc ..

lemma proj_dR : (system logs).dR (RSys.trivialSys qbar HT ι) (proj ι) = proj ι := by
  rw [RSys.dR_eq_iff, system_P]
  exact proj_element ..

lemma inc_hom : hTate.IsHom (system logs) (inc ι) := by
  refine ⟨inc_rat ι, ?_, fun t => ?_⟩
  · rw [inc_dR]; exact (inc_rat ι).of_rat _
  · rw [system_T, ← gl1_hTate_T]; exact element_inc ..

lemma proj_hom : (system logs).IsHom (RSys.trivialSys qbar HT ι) (proj ι) := by
  refine ⟨proj_rat ι, ?_, fun t => ?_⟩
  · rw [proj_dR]; exact (proj_rat ι).of_rat _
  · rw [system_T]; exact proj_element ..

theorem extension_shape : ExtensionShape (system logs) := by
  refine ⟨inc_hom _, inc_dR _, inc_inj _, proj_hom _, proj_dR _, proj_surj _,
    extension_exact _, ?_, ?_, ?_⟩
  · intro w
    ext x
    rw [system, TMatrix.mem_W_iff]
    simp only [Option.forall, matrix_deg, Option.elim_none, Option.elim_some, mul_one, mul_zero]
    split
    · simp [show ¬w < -2 by omega, show ¬w < 0 by omega]
    · split
      · simp only [show ¬w < -2 by omega, show w < 0 by omega,
          false_implies, true_and, forall_true_left]
        exact (range_inc ι x).symm
      · simp [show w < -2 by omega, show w < 0 by omega, funext_iff, Option.forall]
  · intro x
    rw [system, TMatrix.mem_F_iff]
    simp [mulVec, Option.forall, matrix_deg]
  · ext y
    rw [system, ← TMatrix.dual_toSys, TMatrix.mem_FdR_iff, Submodule.mem_span_singleton]
    simp [TMatrix.dual_deg, matrix_deg, funext_iff, Option.forall]
    exact forall_congr' fun _ => eq_comm

end OAI.NumberTheory.Transcendence.MumfordTate.Example
