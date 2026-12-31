module

public import OAI.NumberTheory.Langlands.FiniteRS.Pivot
import OAI.NumberTheory.Langlands.ModularCharacter
import OAI.NumberTheory.Langlands.Unimodular
public import OAI.RepresentationTheory.Langlands.SCusp.Hess.Stationarity
public import OAI.NumberTheory.Langlands.FiniteRS.ConeBounds
import OAI.NumberTheory.Langlands.FiniteRS.PivotMatrix
public import OAI.NumberTheory.Langlands.MatrixHaar

/-!
# Multiplicative pivot slice to additive row integral
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Hess

open MeasureTheory.Langlands NumberTheory.Langlands

open MGL FiniteRS _root_.MeasureTheory MeasureTheory.Measure
open scoped Matrix

variable {K : Type} [NontriviallyNormedField K] {d : ℕ}
local notation "A" => Matrix (Fin 1) (Fin d) K
local notation "B" => Matrix (Fin 1) (Fin 1) K
local notation "G" => MGL 1 K
local notation "Row" => Fin (1+d) → K

local notation "sw" => Nat.add_comm d 1

private def row : B × A ≃+ Row where
  toFun p := cat sw (-(p.2 0)) (p.1 0)
  invFun r := (Matrix.of fun _ j => r (catR sw j), Matrix.of fun _ j => -r (catL sw j))
  left_inv _ := by ext i j <;> fin_cases i <;> simp
  right_inv _ := by apply cat_ext sw <;> simp
  map_add' _ _ := by rw [cat_add]; apply cat_ext sw <;> simp [add_comm]

private lemma row_continuous : Continuous (row (K := K) (d := d)) := by
  apply continuous_pi
  refine cat_cases sw ?_ ?_ <;> intro i <;> simp [row] <;> fun_prop

private lemma row_continuous_symm : Continuous (row (K := K) (d := d)).symm := by
  simp [row]
  constructor <;> fun_prop

private lemma arm_mulVec (a : A) (b : B) (x : Fin d → K) (y : Fin 1 → K) :
    arm (row (b,a)) *ᵥ cat sw x y = cat rfl (-(a *ᵥ x) + b *ᵥ y) x := by
  apply cat_ext (show 1+d = _ from rfl)
  · rintro i
    fin_cases i
    rw [Matrix.mulVec, dotProduct, cat_sum sw]
    simp [arm_apply,row,Matrix.mulVec,dotProduct]
  · rintro i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (catL sw i)]
    · simp [arm_apply, Nat.add_comm]
    · rintro j _ h
      rw [ne_eq, Fin.ext_iff, val_catL] at h
      rw [arm_apply, val_catR, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
    · simp

private lemma arm_pivot (a : A) (g : G) :
    arm (row ((g⁻¹).val,a)) = ((pivot g a)⁻¹).val := by
  apply Units.eq_inv_of_mul_eq_one_left
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨x,y,h⟩ := cat_surj sw (Pi.single i (1:K))
  rw [h, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, arm_mulVec, pivot_mv,
    add_comm (-_), add_assoc, neg_add_cancel, add_zero, Matrix.mulVec_mulVec,
    Units.mul_inv, Matrix.one_mulVec]

private lemma column_row (hd : 0 < d) (g : G) (a : A) :
    columnTest g a = fun _ => row ((g⁻¹).val,a) 0 := by
  rw [columnTest, ite_eq_right hd.ne']
  ext i
  fin_cases i
  have : NeZero d := ⟨hd.ne'⟩
  rw [show (0 : Fin (1+d)) = catL sw 0 from rfl]
  simp [row, Matrix.mulVec, dotProduct, fstVec]

variable [LocalFld K] [IsUltrametricDist K]

private lemma dg_pivot (g : G) (a : A) :
    dg (pivot g a) = dg g := by
  rw [pivot_eq, dg_mul, dg_mul]
  have hsw : dg (swap₂ 1 d rfl (R := K)) = 0 := by
    apply dg_zero
    simp [detNorm, det_swap₂]
    have : uvol (-1 : Kˣ) = 1 := by
      have : uvol (-1 : Kˣ) ^ 2 = 1 := by rw [← map_pow]; simp
      nlinarith [uvol_pos (-1 : Kˣ)]
    rw [this, one_pow]
  rw [hsw]
  simp only [dg, ul, det_embedUL, det_rad₂]
  simp

variable [MeasurableSpace K] [BorelSpace K]

local notation "ma" => matMeasure (Fin 1) (Fin d)
local notation "mb" => matMeasure (Fin 1) (Fin 1)

private lemma toHaar (dx : Measure K) [dx.IsAddHaarMeasure] :
    ∃ μ : Measure Row, μ.IsAddHaarMeasure ∧ ∀ F : Row → ℂ,
      ∫ r, F r ∂μ =
        ∫ p : G × A, detNorm (p.1⁻¹) • F (row ((p.1⁻¹).val,p.2))
          ∂((matrixHaar 1 dx).prod (ma dx)) := by
  let e : B × A ≃ₜ+ Row := ⟨row,row_continuous,row_continuous_symm⟩
  refine ⟨map e ((mb dx).prod (ma dx)), ?_, fun F => ?_⟩
  · have : ((mb dx).prod (ma dx)).IsAddHaarMeasure := by apply prod.instIsAddHaarMeasure
    exact isAddHaarMeasure_map _ e.toAddEquiv.toAddMonoidHom e.continuous e.surjective
      e.toHomeomorph.map_cocompact.le
  have me : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [me.integral_map,
    ← ((preserving_matPull 1 dx).prod (MeasurePreserving.id _)).integral_comp
      (measurableEmbedding_matrix_val.prodMap .id),
    ← matrixHaar_withDensity]
  have := Unimodular.inv (matrixHaar 1 dx)
  have hh := measurePreserving_inv (matrixHaar 1 dx)
  simp only [pow_one]
  have fm : Measurable (fun g : G => (detNorm g).toNNReal) :=
    continuous_detNorm.measurable.real_toNNReal
  rw [prod_withDensity_left continuous_detNorm.measurable.ennreal_ofReal]
  refine (integral_withDensity_eq_integral_smul (fm.comp measurable_fst) _).trans ?_
  rw [← (hh.prod (MeasurePreserving.id _)).integral_comp
      (measurableEmbedding_inv.prodMap .id)]
  congr 1
  ext p : 1
  change Real.toNNReal (detNorm (p.1⁻¹)) • F (row _) = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (detNorm_pos _).le]
  rfl

public theorem row_nonzero (dx : Measure K) [dx.IsAddHaarMeasure]
    (W : MGL (1+d) K → ℂ) (Φ : (Fin 1 → K) → ℂ) (hd : 0 < d) (i : ℤ)
    (hne : ∫ p : G × A,
        (if dg p.1 = i then W (pivot p.1 p.2) * Φ (columnTest p.1 p.2) else 0)
        ∂((matrixHaar 1 dx).prod (ma dx)) ≠ 0) :
    ∃ μ : Measure Row, μ.IsAddHaarMeasure ∧
      ∫ r, fromInv (fun g => if dg g = i then W g else 0) (arm r) *
        Φ (fun _ => r 0) ∂μ ≠ 0 := by
  obtain ⟨μ,hμ,h⟩ := toHaar (d := d) dx
  refine ⟨μ,hμ,?_⟩
  have hp : 0 < (resCard K : ℝ) := by exact_mod_cast lt_trans zero_lt_one (one_lt_resCard K)
  have hn := smul_ne_zero (zpow_pos hp i).ne' hne
  rw [h]
  refine Ne.symm ((Ne.symm hn).trans_eq ?_)
  rw [← integral_smul]
  congr 1
  ext p : 1
  rw [arm_pivot, fromInv_val, inv_inv, dg_pivot, column_row hd, detNorm_dg, dg_inv]
  split
  · rename_i h
    rw [h, neg_neg]
  · simp

end OAI.RepresentationTheory.Langlands.SCusp.Hess
