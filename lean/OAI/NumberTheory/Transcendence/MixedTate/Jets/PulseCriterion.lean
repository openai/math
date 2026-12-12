module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.PulseSamples
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.FlagsTaylor

/-! # Read the flag jet from theta expansion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse

open Exponential.Siegel Filter Topology Theta
open scoped Matrix.Norms.Elementwise

open Matrix Flags Groups MatrixAnalytic

variable {g : ℕ} {ι : Type}

section criterion
variable {m : Type} [Fintype m]
    {r : ℕ} {j : FlagJet g ι r} {Q : GLFlag g}

private lemma leftInverse {A : Matrix m (Fin g) (Jet ι r)}
    (h : Function.Injective (A.map Jet.constant).mulVec) :
    ∃ B : Matrix (Fin g) m (Jet ι r), B * A = 1 := by
  classical
  obtain ⟨L,hL⟩ := (Matrix.toLin' (A.map Jet.constant)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let D := LinearMap.toMatrix' L
  have e : D * A.map Jet.constant = 1 := by
    simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hL
  let B := D.map (algebraMap ℂ (Jet ι r))
  have e' : B.map Jet.constant = D :=
    Matrix.ext fun _ _ => (Jet.constant (ι := ι) (r := r)).commutes _
  have hu : IsUnit (B * A).det := by
    rw [Jet.isUnit_iff, Jet.constant.map_det]
    change ((B*A).map Jet.constant).det ≠ _
    rw [Matrix.map_mul,e',e,det_one]
    exact one_ne_zero
  exact ⟨(B*A)⁻¹ * B, by rw [Matrix.mul_assoc, nonsing_inv_mul _ hu]⟩

private lemma criterion (H : Matrix m (Idx g) (Jet ι r))
    (ann : H * Flags.image Q j = 0)
    (ratl : IsRationalPoint qbar H)
    (inj : Function.Injective ((H.map Jet.constant).submatrix id Sum.inr).mulVec) :
    Admissible Q j ∧ IsRationalPoint qbar (act Q j) := by
  let A := H.submatrix id Sum.inr
  let C := H.submatrix id Sum.inl
  obtain ⟨B,hB⟩ := leftInverse (A := A) inj
  have split : H = fromCols C A := Matrix.ext (by rintro i (_|_) <;> rfl)
  rw [split,← panes,fromCols_mul_fromRows] at ann
  have he : Admissible Q j ∧ act Q j = B * C := by
    have e := congrArg (B * ·) ann
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,hB,
        Matrix.one_mul,Matrix.mul_zero] at e
    exact act_graph.mpr (eq_neg_of_add_eq_zero_right e)
  have key : A * act Q j = C := by
    rw [he.1.bottom_eq, Matrix.mul_neg, ← Matrix.mul_assoc, ← sub_eq_add_neg, sub_eq_zero] at ann
    have e := congrArg (fun M : Matrix m (Fin g) (Jet ι r) => M * (top Q j)⁻¹) ann
    simpa only [Matrix.mul_assoc,mul_nonsing_inv _ (admissible_iff.mp he.1),Matrix.mul_one]
      using e.symm
  refine ⟨he.1, fun σ hσ => ?_⟩
  let σ' := Jet.twistHom (ι := ι) (r := r) σ
  have eA : A.map σ' = A :=
    Matrix.ext fun i k => Matrix.ext_iff.mpr (ratl σ hσ) i (.inr k)
  have eC : C.map σ' = C :=
    Matrix.ext fun i k => Matrix.ext_iff.mpr (ratl σ hσ) i (.inl k)
  have e := congrArg (fun M => B * M.map σ') key
  simp only [Matrix.map_mul,eA,eC,← Matrix.mul_assoc,hB,Matrix.one_mul] at e
  exact e.trans he.2.symm

end criterion

variable {P : Power g}

def transverse (τ : Mat g) (Q : GLFlag g) : Prop :=
  ∀ z, zone τ ((Q⁻¹).val *ᵥ side g z) = 0 → z = 0

private abbrev Ratios (P : Power g) (τ : Mat g) :=
  P.K × {b : P.K // F τ b 0 ≠ 0}

private def rows (P : Power g) (τ : Mat g) (Q : GLFlag g) (z : Mat g) :
    Matrix (Ratios P τ) (Idx g) ℂ :=
  of fun i k => fderiv ℂ (ratio z i.1 i.2) 0
    ((Q⁻¹).val *ᵥ Pi.single k 1)

variable {τ : Mat g} {Q : GLFlag g}

private lemma rows_mul (z : Mat g) (i : Ratios P τ) (v) :
    (rows P τ Q z *ᵥ v) i =
    fderiv ℂ (ratio z i.1 i.2) 0 ((Q⁻¹).val *ᵥ v) := by
  induction v using Pi.single_induction with
  | zero => simp
  | add _ _ e e' => rw [mulVec_add,Pi.add_apply,e,e',mulVec_add,map_add]
  | single k x =>
    rw [show Pi.single k x = x • (Pi.single k (1 : ℂ) : Betti g) by
        ext; simp [Pi.single_apply],
      mulVec_smul,mulVec_smul,map_smul,Pi.smul_apply,mulVec_single_one]
    rfl

private lemma rows_image (z : Mat g) :
    rows P τ Q z * Flags.image Q z = 0 := by
  have hz : W z * graph z = 0 := by
    simp [W,graph,fromCols_mul_fromRows]
  ext i k
  let v := (graph z).col k
  have hv : zone z v = 0 :=
    funext fun j => Matrix.ext_iff.mpr hz j k
  have hs := rows_mul (Q := Q) z i (Q.val *ᵥ v)
  rw [mulVec_mulVec v (Q⁻¹).val,Units.inv_mul,one_mulVec] at hs
  simp only [Flags.image,Algebra.algebraMap_self]
  refine hs.trans ?_
  let f := ratio z i.1 i.2
  change fderiv ℂ f 0 v = 0
  by_cases hd : DifferentiableAt ℂ f 0
  · have eq : (fun t : ℂ => f (t • v)) = (fun _ => f 0) := by
      funext t; simp [f,ratio,F,hv]
    have hl : HasDerivAt (fun t : ℂ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
    have hfd : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • v) := by
      simpa using hd.hasFDerivAt
    rw [← (hfd.comp_hasDerivAt 0 hl).deriv]
    simp [Function.comp_def,eq]
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

private lemma rows_inj (h : P.Good τ) (q : transverse τ Q) :
    Function.Injective ((rows P τ Q τ).submatrix id Sum.inr).mulVec := by
  refine (injective_iff_map_eq_zero
    ((rows P τ Q τ).submatrix id Sum.inr).mulVecLin).mpr ?_
  intro z hz
  have hz' : rows P τ Q τ *ᵥ side g z = 0 := by
    ext i
    simp only [mulVec,dotProduct,Fintype.sum_sum_type]
    change (∑ k, _ * (0 : ℂ)) + _ = _
    simp only [mul_zero,Finset.sum_const_zero,zero_add]
    exact congrFun hz i
  refine q _ (h.tangent (z := 0) _ fun a b hb => ?_)
  let i : Ratios P τ := ⟨a,b,by simpa [F]⟩
  have hv := congrFun hz' i
  rw [rows_mul] at hv
  let f z := P.F τ z a / P.F τ z b
  change fderiv ℂ (f ∘ zone τ) _ _ = 0 at hv
  have hf : AnalyticAt ℂ f 0 :=
    (h.analytic_coord 0 a).div (h.analytic_coord 0 b) hb
  rw [fderiv_comp _ (by rw [map_zero]; exact hf.differentiableAt)
        (zone τ).differentiableAt, map_zero,(zone τ).fderiv] at hv
  exact hv

/-- Main theta jet transfer. -/
theorem Variation.transfer [Analytic.SmoothChow] [Fintype ι]
    {T : (ι → ℂ) → Mat g} (u : Variation T)
    (h : P.Good (T 0)) (q : transverse (T 0) Q)
    (hs : ∀ (b : P.K), F (T 0) b 0 ≠ 0 →
      ∀ k, Nonempty (Stage (T 0) b ((Q⁻¹).val *ᵥ Pi.single k 1)))
    (r : ℕ) :
    Admissible Q (jetMatrix r T) ∧ IsRationalPoint qbar (act Q (jetMatrix r T)) := by
  classical
  let A := rows P (T 0) Q ∘ T
  have ha : AnalyticAt ℂ A 0 :=
    analyticAt_matrix_iff.mpr fun i k => analytic_gradient u.analytic h i.2.property _
  refine criterion (jetMatrix r A) ?_ ?_ ?_
  · rw [← jetMatrix_image _ u.analytic,
        ← jetMatrix_mul _ ha ((analyticAt_image Q _).comp u.analytic)]
    simp only [A,Function.comp_apply,rows_image,jetMatrix_const]
    simp
  · have rat (i k) : IsRationalPoint qbar (jetMatrix r A i k) := by
      refine Jet.rational_line _ fun v n hn => ?_
      rw [jetMatrix_apply,line_jet (ha.matrix_apply i k) _ hn,coeff_taylorSeries]
      exact ⟨⟨_, qbar.div_mem (u.gradient (a := i.1) h i.2.property
        (hs _ i.2.property k) _ (fun _ => by simp) n)
          (qbar.natCast_mem _)⟩,rfl⟩
    exact fun σ hσ => Matrix.ext fun i k => rat i k σ hσ
  · rw [constant_jetMatrix _ ha]
    exact rows_inj h q

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse
