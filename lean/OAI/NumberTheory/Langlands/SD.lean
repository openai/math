module

public import OAI.MeasureTheory.Langlands.ProductOrZero

public import OAI.NumberTheory.Langlands.Jacobian
public import OAI.NumberTheory.Langlands.HaarBase
import OAI.NumberTheory.Langlands.ModularCharacter

/-!
# Haar measure on a semidirect product

For a semidirect product `P = U ⋊ L`, in coordinates **L then U** we can take
the product of left Haar measures. In coordinates **U then L** the formula
also includes the inverse Jacobian of the conjugation action of L on U.

The modular character on L picks up the same Jacobian.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace OAI.NumberTheory.Langlands

variable (U L P : Type*)
  [Group U] [TopologicalSpace U]
  [Group L] [TopologicalSpace L]
  [Group P] [TopologicalSpace P]

/-- Semidirect coordinates. -/
structure SD where
  i : U →* P
  j : L →* P
  equiv : U × L ≃ₜ P
  eq_mul (p : U × L) : equiv p = i p.1 * j p.2
  act : L → U → U
  rel (l : L) (u : U) : j l * i u = i (act l u) * j l

namespace SD

open MeasureTheory.Langlands

variable {U L P}
variable (S : SD U L P)

@[fun_prop]
lemma continuous_i : Continuous S.i :=
  (S.equiv.continuous.comp (continuous_id.prodMk (continuous_const (y := 1)))).congr
    fun u ↦ by simp [S.eq_mul]

@[fun_prop]
lemma continuous_j : Continuous S.j :=
  (S.equiv.continuous.comp ((continuous_const (y := 1)).prodMk continuous_id)).congr
    fun l ↦ by simp [S.eq_mul]

lemma surject (p : P) : ∃ u l, p = S.i u * S.j l :=
  ⟨_, _, (S.equiv.apply_symm_apply p).symm.trans (S.eq_mul _)⟩

lemma rel' (u : U) (l : L) :
    S.i u * S.j l = S.j l * S.i (S.act l⁻¹ u) := by
  have h := S.rel l⁻¹ u
  rw [map_inv] at h
  rw [← mul_right_inj (S.j l)⁻¹, ← mul_assoc, h, inv_mul_cancel_right, inv_mul_cancel_left]

variable [IsTopologicalGroup U] [IsTopologicalGroup L] [IsTopologicalGroup P]

/-- Coordinates in reverse order. -/
def rev : L × U ≃ₜ P :=
  (Homeomorph.prodComm L U).trans (Homeomorph.inv _ |>.trans
    (S.equiv.trans (Homeomorph.inv P)))

lemma rev_apply (p : L × U) : S.rev p = S.j p.1 * S.i p.2 := by
  change (S.equiv (p.2⁻¹, p.1⁻¹))⁻¹ = _
  simp [eq_mul]

variable [MeasurableSpace U] [MeasurableSpace L] [MeasurableSpace P]
variable (du : Measure U) (dl : Measure L)

/-- Product Haar measure transferred to semidirect product. -/
def haar : Measure P :=
  mapOrZero S.rev (prodOrZero dl du)

lemma haar_eq_map [SFinite du] [BorelSpace (L × U)] [BorelSpace P] :
    S.haar du dl = (dl.prod du).map S.rev := by
  rw [haar, prodOrZero_eq_prod, mapOrZero_eq_map S.rev.measurable.aemeasurable]

variable [LocallyCompactSpace U] [SecondCountableTopology U] [T2Space U] [BorelSpace U]
  [LocallyCompactSpace L] [SecondCountableTopology L] [T2Space L] [BorelSpace L]
  [LocallyCompactSpace P] [SecondCountableTopology P] [T2Space P] [BorelSpace P]
  [IsHaarMeasure du] [IsHaarMeasure dl]

section

omit [T2Space U] [LocallyCompactSpace L] [SecondCountableTopology L] [T2Space L]
  [LocallyCompactSpace P] [SecondCountableTopology P] [T2Space P] [dl.IsHaarMeasure]

lemma lintegral_haar_rev {f : P → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂S.haar du dl = ∫⁻ l, ∫⁻ u, f (S.j l * S.i u) ∂du ∂dl := by
  rw [haar_eq_map, lintegral_map hf S.rev.measurable, lintegral_prod (fun a ↦ f (S.rev a))
    (hf.comp S.rev.measurable).aemeasurable]
  simp_rw [rev_apply]

lemma lintegral_haar {δ : L → ℝ} (h : ∀ l, HasJacobian du du (S.act l) (δ l))
    {f : P → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂S.haar du dl =
      ∫⁻ l, ENNReal.ofReal (δ l)⁻¹ * ∫⁻ u, f (S.i u * S.j l) ∂du ∂dl := by
  rw [lintegral_haar_rev _ _ _ hf]
  simp_rw [S.rel]
  exact lintegral_congr fun l ↦ (h l).lintegral (fun u ↦ f (S.i u * S.j l))

end

instance : IsHaarMeasure (S.haar du dl) where
  toIsFiniteMeasureOnCompacts := by
    rw [haar_eq_map]
    exact IsFiniteMeasureOnCompacts.map _ S.rev
  toIsOpenPosMeasure := by
    rw [haar_eq_map]
    exact S.rev.continuous.isOpenPosMeasure_map S.rev.surjective
  map_mul_left_eq_self p := by
    obtain ⟨u₀, l₀, rfl⟩ := S.surject p
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    have hm : Measurable (S.i u₀ * S.j l₀ * ·) := by fun_prop
    rw [lintegral_map hf hm, lintegral_haar_rev _ _ _ (f := fun p ↦ f (S.i u₀ * S.j l₀ * p))
        (hf.comp hm),
      lintegral_haar_rev _ _ _ hf]
    conv_rhs =>
      rw [← lintegral_mul_left_eq_self _ l₀]
    refine lintegral_congr fun l ↦ ?_
    conv_rhs =>
      rw [← lintegral_mul_left_eq_self _ (S.act (l₀ * l)⁻¹ u₀)]
    refine lintegral_congr fun u ↦ ?_
    rw [← mul_assoc, mul_assoc (S.i u₀), ← map_mul, S.rel', map_mul S.i, mul_assoc]

variable {du dl}

omit [SecondCountableTopology P] [T2Space P]

omit [SecondCountableTopology L] [T2Space L] in
lemma modular_i (u : U) :
    modularCharacter (S.i u) = modularCharacter u := by
  let du : Measure U := Measure.haar
  let dl : Measure L := Measure.haar
  refine modularCharacter_eq_of_map (S.haar du dl) _ _
    (Measure.ext_of_lintegral _ fun f hf ↦ ?_)
  have hm : Measurable (· * S.i u) := by fun_prop
  rw [lintegral_map hf hm, lintegral_smul_measure,
    lintegral_haar_rev _ _ _ (f := fun p ↦ f (p * S.i u)) (hf.comp hm),
    lintegral_haar_rev _ _ _ hf, ENNReal.smul_def, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  simp_rw [mul_assoc, ← map_mul]
  exact lintegral_congr fun l ↦ lintegral_mul_right (fun x ↦ f (S.j l * S.i x)) u

omit [T2Space U]

lemma modular_j_aux (l : L) {c : ℝ} (h : HasJacobian du du (S.act l⁻¹) c) :
    modularCharacter (S.j l) = modularCharacter l * c.toNNReal⁻¹ := by
  let dl : Measure L := Measure.haar
  refine modularCharacter_eq_of_map (S.haar du dl) _ _
    (Measure.ext_of_lintegral _ fun f hf ↦ ?_)
  have hm : Measurable (· * S.j l) := by fun_prop
  rw [lintegral_map hf hm, lintegral_smul_measure,
    lintegral_haar_rev _ _ _ (f := fun p ↦ f (p * S.j l)) (hf.comp hm),
    lintegral_haar_rev _ _ _ hf, mul_comm (modularCharacter l), mul_smul,
    ← lintegral_mul_right (fun y ↦ ∫⁻ u, f (S.j y * S.i u) ∂du) l,
    ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun y ↦ ?_
  calc
    _ = ∫⁻ u, f (S.j (y * l) * S.i (S.act l⁻¹ u)) ∂du :=
      lintegral_congr fun u ↦ by rw [map_mul, mul_assoc, S.rel', mul_assoc]
    _ = _ := by
      rw [h.lintegral (fun u ↦ f (S.j (y * l) * S.i u)), ENNReal.ofReal, Real.toNNReal_inv]

lemma modular_j (l : L) {c : ℝ} (h : HasJacobian du du (S.act l) c) :
    (modularCharacter (S.j l) : ℝ) = modularCharacter l * c := by
  have e := S.modular_j_aux l⁻¹ (by rw [inv_inv]; exact h)
  rw [map_inv, map_inv, map_inv, ← mul_inv, inv_inj] at e
  rw [e, NNReal.coe_mul, Real.coe_toNNReal _ h.pos.le]

end SD
end OAI.NumberTheory.Langlands
