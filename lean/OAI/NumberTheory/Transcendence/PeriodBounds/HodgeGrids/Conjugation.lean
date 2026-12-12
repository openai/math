module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Coordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex

/-!
# Complex conjugation

On complex labels; compatible with the convention that wire
coordinates are paired via the real part of a complex bilinear form.
For *Arithmetic estimates* (§G.1);
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology Matrix
open scoped Alphabet

section pairing

variable {I : Type}

/-- Standard pairing between wires and labels. -/
def wirePair [Fintype I] (w x : I → ℂ) : ℝ :=
  (w ⬝ᵥ x).re

/-- Standard real coordinates. -/
def reCoords (x : I → ℂ) : I × Bool → ℝ :=
  fun i => if i.2 then (x i.1).im else (x i.1).re

variable [Fintype I]

lemma wirePair_sum (w x : I → ℂ) :
    wirePair w x = ∑ i, ((w i).re * (x i).re - (w i).im * (x i).im) := by
  simp [wirePair, dotProduct, Complex.re_sum]

lemma wirePair_star (w x : I → ℂ) :
    wirePair (star w) (star x) = wirePair w x := by
  simp [wirePair_sum]

lemma wirePair_mul [DecidableEq I] {g : Matrix I I ℂ} (hg : IsUnit g)
    (w x : I → ℂ) :
    wirePair (g *ᵥ w) (g⁻¹.transpose *ᵥ x) = wirePair w x := by
  unfold wirePair
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hg), one_mulVec]

lemma reCoords_mulVec {J : Type} (g : Matrix J I ℂ) (x : I → ℂ) :
    reCoords (g *ᵥ x) = realify g *ᵥ reCoords x := by
  funext ⟨i,p⟩
  cases p <;> simp [reCoords, realify, mulVec, dotProduct, Fintype.sum_prod_type,
    Complex.re_sum, Complex.im_sum, add_comm, sub_eq_add_neg]

lemma reCoords_star (x : I → ℂ) :
    reCoords (star x) = conjMatrix I *ᵥ reCoords x := by
  classical
  funext ⟨i,p⟩
  cases p <;> simp [conjMatrix, mulVec_diagonal, reCoords]

end pairing

lemma conjMatrix_def (I : Type) [DecidableEq I] :
    conjMatrix I = diagonal (fun i => if i.2 then -1 else 1) := by
  unfold conjMatrix
  congr 1
  exact Subsingleton.elim _ _

section
variable (I : Type) [Fintype I] [DecidableEq I]

lemma conjMatrix_mul_self : conjMatrix I * conjMatrix I = 1 := by
  rw [conjMatrix_def, diagonal_mul_diagonal, ← diagonal_one]
  congr; funext i; split <;> norm_num

lemma isUnit_conjMatrix : IsUnit (conjMatrix I) :=
  ⟨⟨_,_,conjMatrix_mul_self _,conjMatrix_mul_self _⟩,rfl⟩

lemma abs_det_conjMatrix : |(conjMatrix I).det| = 1 := by
  rw [conjMatrix_def, det_diagonal, Finset.abs_prod]
  exact Finset.prod_eq_one (fun _ _ => by split <;> simp)

lemma inv_conjMatrix : (conjMatrix I)⁻¹ = conjMatrix I :=
  inv_eq_right_inv (conjMatrix_mul_self I)

end

lemma conjMatrix_realify {I J : Type} [Fintype I] [Fintype J]
    (g : Matrix I J ℂ) :
    conjMatrix I * realify g = realify (g.map (starRingEnd ℂ)) * conjMatrix J := by
  classical
  rw [conjMatrix_def, conjMatrix_def]
  ext ⟨i,p⟩ ⟨j,q⟩
  rw [diagonal_mul, mul_diagonal]
  cases p <;> cases q <;> simp [realify]

lemma reindex_conjMatrix {I J : Type} (e : I ≃ J) :
    Matrix.reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _))
      (conjMatrix I) = conjMatrix J := by
  classical
  ext ⟨i,p⟩ ⟨j,q⟩
  simp [Matrix.reindex_apply, conjMatrix_def, diagonal_apply]

lemma conjMatrix_det_ne (I : Type) [Fintype I] [DecidableEq I] :
    (conjMatrix I).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp (isUnit_conjMatrix _)).ne_zero

namespace StateSpace
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

section

variable [ActLaw] {I : Type} [Finite I]

lemma conj_conj (x : ComplexState A t I) : x.conj.conj = x := by
  classical
  let := Fintype.ofFinite I
  rw [conj, conj, ← act_mul (conjMatrix_det_ne _) (conjMatrix_det_ne _),
    conjMatrix_mul_self, act_one]

lemma isometry_conj : Isometry (conj : ComplexState A t I → _) := by
  classical
  let := Fintype.ofFinite I
  exact isometry_act (conjMatrix_det_ne _)

open OAI.NumberTheory.Transcendence.Schanuel.CAT in
lemma wMap_conj : WMap (conj : ComplexState A t I → _) := by
  classical
  let := Fintype.ofFinite I
  exact wMap_act (conjMatrix_det_ne _)

lemma Localized.conj {x : ComplexState A t I} (hx : x.Localized) : x.conj.Localized := by
  classical
  let := Fintype.ofFinite I
  exact localized_act hx (conjMatrix_det_ne _)

lemma length_conj {x : ComplexState A t I} (hx : x.Localized) :
    x.conj.length = x.length := by
  classical
  let := Fintype.ofFinite I
  rw [conj, length_act hx (conjMatrix_det_ne _),
    Real.norm_eq_abs, abs_det_conjMatrix, Real.log_one, mul_zero, sub_zero]

end

section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Digit] in
lemma det_map_star (g : Matrix I I ℂ) :
    (g.map (starRingEnd ℂ)).det = starRingEnd ℂ g.det :=
  ((starRingEnd ℂ).map_det g).symm

variable [ActLaw] [RealifyLaw]

lemma conj_label {g : Matrix I I ℂ} (hg : g.det ≠ 0) (x : ComplexState A t I) :
    (x.label g).conj = x.conj.label (g.map (starRingEnd ℂ)) := by
  simp only [conj, label]
  rw [← act_mul (conjMatrix_det_ne _) _, conjMatrix_realify, act_mul _ (conjMatrix_det_ne _)]
  · simpa [det_realify, det_map_star] using hg
  · simpa [det_realify] using hg

lemma conj_wire [ContragredientLaw] {g : Matrix I I ℂ} (hg : g.det ≠ 0) (x : ComplexState A t I) :
    (x.wire g).conj = x.conj.wire (g.map (starRingEnd ℂ)) := by
  have him : (g.map (starRingEnd ℂ))⁻¹ = g⁻¹.map (starRingEnd ℂ) := by
    apply inv_eq_right_inv
    rw [← Matrix.map_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
      Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  rw [wire_eq_label, wire_eq_label, conj_label, him]
  · rfl
  · simpa [det_nonsing_inv, Ring.inverse_eq_inv] using hg

end

section

variable [ActBlockLaw]
variable {I J : Type} [Finite I] [Finite J]

lemma conj_creindex (e : I ≃ J) (x : ComplexState A t I) :
    (x.creindex e).conj = x.conj.creindex e := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [conj, creindex]
  rw [← reindex_conjMatrix e, act_reindex (conjMatrix_det_ne _)]

lemma conj_cpile (x : J → ComplexState A t I) :
    (cpile x).conj = cpile (fun j => (x j).conj) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let m := (blockDiagonal (fun _ : J => conjMatrix I)).submatrix Prod.swap Prod.swap
  let e := (Equiv.prodAssoc J I Bool).symm
  have eq : Matrix.reindex e e m = conjMatrix (J × I) := by
    ext ⟨⟨i,j⟩,p⟩ ⟨⟨k,l⟩,q⟩
    simp [e, m, Matrix.reindex_apply, conjMatrix_def, diagonal_apply]
    simp only [and_comm (b := i = k), and_assoc]
  have det : m.det ≠ 0 := by
    simpa using (eq ▸ conjMatrix_det_ne (J × I) : (Matrix.reindex e e m).det ≠ 0)
  simp only [cpile, conj]
  rw [← eq, act_reindex det, act_pile (fun _ => conjMatrix_det_ne I) x]

lemma conj_cfamily (x : J → ComplexState A t Unit) :
    (cfamily x).conj = cfamily (fun j => (x j).conj) := by
  simp only [cfamily, conj_creindex, conj_cpile]

lemma conj_pair (x y : ComplexState A t Unit) :
    (pair x y).conj = pair x.conj y.conj := by
  simp only [pair, conj_cfamily]
  congr
  funext i
  cases i <;> rfl

lemma conj_ctensor (x : ComplexState A t I) (y : ComplexState A t J) :
    (x.ctensor y).conj = x.conj.ctensor y.conj := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let m := fromBlocks (conjMatrix I) 0 0 (conjMatrix J)
  let e := (Equiv.sumProdDistrib I J Bool).symm
  have eq : Matrix.reindex e e m = conjMatrix (I ⊕ J) := by
    ext ⟨i,p⟩ ⟨j,q⟩
    cases i <;> cases j <;> simp [e, m, Matrix.reindex_apply, conjMatrix_def, diagonal_apply]
  have det : m.det ≠ 0 := by
    simpa using (eq ▸ conjMatrix_det_ne (I ⊕ J) : (Matrix.reindex e e m).det ≠ 0)
  simp only [ctensor, conj]
  rw [← eq, act_reindex det, act_tensor (conjMatrix_det_ne _) (conjMatrix_det_ne _)]

end

lemma Maxwell.conj [ActLaw] [ActBlockLaw] [RealifyLaw]
    {I : Type} [Finite I] {x : ComplexState A t I} (h : x.Maxwell) :
    x.conj.Maxwell := by
  classical
  let := Fintype.ofFinite I
  intro J _ _ g hg
  rw [show x.conj.cpower J = (x.cpower J).conj from (conj_cpile _).symm]
  have det : (mixMatrix I g).det ≠ 0 := by
    have dg : g.det ≠ 0 := by
      intro z
      simpa [det_mul, z] using congrArg Matrix.det hg
    simp [mixMatrix, det_kronecker, dg]
  apply (isometry_conj).injective
  rw [conj_label det, conj_conj]
  let g' := g.map (starRingEnd ℂ)
  have eq : (mixMatrix I g).map (starRingEnd ℂ) = mixMatrix I g' := by
    ext i j
    by_cases z : i.2 = j.2 <;> simp [mixMatrix, g', one_apply, z]
  rw [eq]
  apply h
  have eq' : star g' = (star g).map (starRingEnd ℂ) := by
    ext i j
    rfl
  rw [eq', ← Matrix.map_mul, hg]
  exact Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)

omit [Digit] in
lemma moderate_conjMatrix (I : Type) [Fintype I] [DecidableEq I] :
    Moderate 0 (conjMatrix I) := by
  rw [Moderate, inv_conjMatrix, and_self, Real.exp_zero]
  refine ⟨conjMatrix_det_ne _, ?_⟩
  rw [conjMatrix_def]
  intro i j
  rw [diagonal_apply]
  split
  · split <;> norm_num
  · simp

end StateSpace

lemma StateSpace.conj_close [Digit] [StateSpace.ModerateLaw] {I : Type} [Finite I] (w) (a : Bond) :
    ∃ b, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S} {x : ComplexState A t I}, x.Close a S → x.conj.Close b S := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨b,h⟩ := act_close (ι := I × Bool) w a 0
  refine ⟨b, ?_⟩
  intro _ _ _ _ ht _ _ hx
  exact h ht hx (g := conjMatrix I) (by rw [zero_mul]; exact moderate_conjMatrix _)

end OAI.NumberTheory.Transcendence.PeriodBounds
