module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pollen
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.RepeatAPI

/-!
# Volume for repeated individuals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix

variable (M : ModeAlg) {ι κ : Type}

def age (D : M.Sq ι) := D + (M.a⁻¹ - 1) • M.eye _

lemma strip_age (D : M.Sq ι) :
    M.strip (M.age D) = MatrixVolume.actual M.a (M.strip D) := by
  let : DecidableEq ι := fun _ _ => Classical.propDecidable _
  have he : MatrixVolume.base M.a ι = (M.a⁻¹ • 1 : MatrixVolume.Sq M.n ι) :=
    Matrix.ext fun i j => by
      simp [MatrixVolume.base, diagonal_apply, MatrixVolume.diagVal, Matrix.one_apply, smul_ite]
  rw [age, M.eye_eq, M.strip_add, M.strip_smul, M.strip_one, MatrixVolume.actual, he,
    sub_smul, one_smul]
  abel

lemma hermitian_age {D : M.Sq ι} (h : D.IsHermitian) : (M.age D).IsHermitian :=
  h.add (M.hermitian_eye.smul (by rfl))

lemma age_attach (D : M.Sq ι) B (C : M.Sq κ) :
    M.age (M.attach D B C) = M.attach (M.age D) B (M.age C) := by
  rw [age, M.eye_attach, ← M.attach_smul, ← M.attach_add, smul_zero, add_zero]
  rfl

lemma age_twin (D : M.Sq Unit) :
    MatrixVolume.width M.a (M.strip (M.age D)) () = 1 + M.a * (M.tr D - 1) := by
  rw [MatrixVolume.width, age, M.eye_eq, M.strip_add, M.strip_smul, M.strip_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, MatrixVolume.theta_add,
    MatrixVolume.theta_smul, MatrixVolume.theta_one M.n_pos]
  change M.a * (M.theta _ + _ * 1) = _
  rw [← M.tr_twin, M.twin_apply_unit]
  field_simp [M.a_pos.ne']
  ring

def chorus (r : ℕ) (D : M.Sq ι) : M.Sq (ι × Fin r) :=
  D.submatrix Prod.fst Prod.fst + (1 - M.a⁻¹) • M.eye _

lemma age_chorus (r) (D : M.Sq ι) :
    M.age (M.chorus r D) = D.submatrix Prod.fst Prod.fst := by
  rw [age, chorus, add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]

lemma hermitian_chorus (r) {D : M.Sq ι} (h : D.IsHermitian) :
    (M.chorus r D).IsHermitian :=
  (h.submatrix _).add (M.hermitian_eye.smul (by rfl))

variable [Fintype ι]

lemma square_eq_quad (D : M.Sq ι) (x : M.Probe ι) :
    M.eval D (M.square x) =
      MatrixVolume.quad (M.strip D) (fun i => (x i).val) := by
  rw [MatrixVolume.quad, show MatrixVolume.col (fun i => (x i).val) = M.strip (M.col x) from rfl,
    ← M.strip_conjTranspose, ← M.strip_mul, ← M.strip_mul, ← M.twin_mix, M.eval_square]
  rfl

variable {V : MatrixVolume.Volume M.n}
  [MatrixVolume.MixedTheorem] [MatrixVolume.RepetitionTheorem]

lemma pollen_chorus (l : MatrixVolume.Laws M.A M.a V) {r : ℕ} (ha : M.a = r)
    {D : M.Sq ι} (h : M.PD D) :
    M.pollen V (fun _ => false) (M.chorus r D) =
      (r.factorial : ℝ)^Fintype.card ι * M.det D := by
  rw [M.pollen_single l (M.hermitian_chorus _ h.hermitian), ← M.strip_age,
    M.age_chorus, ← M.factor_strip]
  exact (MatrixVolume.RepetitionTheorem.result l ha).volume
    ((M.herm_strip _).mpr h.hermitian) ((M.pos_strip _).mpr h)

omit [MatrixVolume.RepetitionTheorem] in
lemma pollen_augment (l : MatrixVolume.Laws M.A M.a V)
    {D : M.Sq ι} (h : D.IsHermitian) (x : M.Probe ι) {C : M.Sq Unit} (hc : C.IsHermitian)
    {t : ℝ} (ht : 1 + M.a * (M.tr C - 1) = t) :
    M.pollen V (fun _ => false) (M.attach D (M.col x) C) =
      V.v (MatrixVolume.augment M.a (M.strip (M.age D)) (fun i => (x i).val) t) := by
  have hd : (M.attach D (M.col x) C).IsHermitian :=
    (M.hermitian_attach ..).mpr ⟨h,hc⟩
  rw [M.pollen_single l hd, ← M.strip_age]
  apply l.congr ((M.herm_strip _).mpr (M.hermitian_age hd))
    (((M.herm_strip _).mpr (M.hermitian_age h)).augment (fun i => (x i).property) _ _)
  rw [M.age_attach, M.strip_attach]
  constructor
  · rintro (i|_)
    · rfl
    apply (mul_right_inj' M.a_pos.ne').mp
    exact ((M.age_twin C).trans ht).trans (MatrixVolume.width_diag M.n_pos M.a_pos.ne' t).symm
  · rintro (_|_) (_|_) h <;> try rfl
    exact (h rfl).elim

lemma pollen_chorus_probe (l : MatrixVolume.Laws M.A M.a V) {r : ℕ} (ha : M.a = r)
    {D : M.Sq ι} (h : M.PD D) (x : M.Probe ι) {C : M.Sq Unit} (hc : C.IsHermitian)
    {t : ℝ} (ht : 1 + M.a * (M.tr C - 1) = t) :
    M.pollen V (fun _ => false) (M.attach (M.chorus r D) (M.col (x ∘ Prod.fst)) C) =
      max (t - M.a * M.eval (M.inv D) (M.square x)) 0 *
        M.pollen V (fun _ => false) (M.chorus r D) := by
  have he := M.hermitian_chorus r h.hermitian
  rw [M.pollen_augment l he _ hc ht, M.pollen_single l he, ← M.strip_age,
    M.age_chorus, M.square_eq_quad, M.strip_inv]
  exact (MatrixVolume.RepetitionTheorem.result l ha).probe
    ((M.herm_strip _).mpr h.hermitian) ((M.pos_strip _).mpr h) (fun i => (x i).property) t

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
