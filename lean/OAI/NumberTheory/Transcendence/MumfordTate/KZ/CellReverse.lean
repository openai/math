module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Capture
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.PeriodFormula
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Integration
public import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareForms
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BettiSpec

/-!
# Cell periods → KZ periods
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open Set Filter Topology

open Cell AlgebraicGeometry Betti Geo MeasureTheory
open Effective Effective.NForms

variable {n : ℕ}

private def colMap (y : Fin n → ℂ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (y i)

private lemma colMap_apply (y : Fin n → ℂ) (x) : colMap y x = ∑ i, x i • y i := by
  simp [colMap]

private lemma colMap_e (y : Fin n → ℂ) (i) : colMap y (timeVector i) = y i := by
  simp [colMap_apply, timeVector, Pi.single_apply]

lemma sa_partials {f : (Fin n → ℝ) → ℂ} (hf : SA ∅ f) :
    SA ∅ (fun x i => fderiv ℝ f x (timeVector i)) := by
  let P (x : Fin n → ℝ) (y : Fin n → ℂ) := HasFDerivAt f (colMap y) x
  have hP : SA ∅ (fun q : _ × _ => P q.1 q.2) := by
    simp only [P, hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds, colMap_apply]
    sadef
  refine SA.of_iff (fun x y => P x y ∨ ((¬ ∃ z, P x z) ∧ y = 0)) (by sadef) ?_
  intro x y
  by_cases hd : DifferentiableAt ℝ f x
  · have hd' : P x (fun i => fderiv ℝ f x (timeVector i)) := by
      unfold P
      convert hd.hasFDerivAt using 1
      ext x'
      simp only [colMap_apply, ← map_smul, ← map_sum]
      congr
      ext i
      simp [timeVector, Pi.single_apply]
    constructor
    · rintro rfl; exact .inl hd'
    · rintro (py | ⟨h, _⟩)
      · rw [HasFDerivAt.fderiv py]
        exact funext (colMap_e y)
      exact (h ⟨_, hd'⟩).elim
  · rw [fderiv_zero_of_not_differentiableAt hd]
    have hn (z) : ¬ P x z := fun h => hd ⟨_, h⟩
    simp [hn]
    exact eq_comm

variable {K : Type} [Field K] {X : SchFT K} {σ : K →+* ℂ}

lemma sa_integrandWord {F : (Fin n → ℝ) → X.pt (Sp.pt σ)} (hF : SA ∅ F)
    (a : Γ(X.X, ⊤)) (b : Fin n → Γ(X.X, ⊤)) :
    SA ∅ (NForms.integrandWord σ F a b) := by
  have he (c) : SA ∅ (fun x => (F x).val.evalΓ c) :=
    (hF.val.rawOf ⊤ c).congr (fun _ => Scheme.pt.eval_rawOf_top ..)
  have hd (j k) := (sa_partials (he (b j))).app k
  unfold NForms.integrandWord
  simp only [Matrix.det_apply', Matrix.of_apply]
  sadef

lemma sa_integrand {F : (Fin n → ℝ) → X.pt (Sp.pt σ)} (hF : SA ∅ F)
    (l) : SA ∅ (NForms.integrand σ F l) := by
  induction l with
  | nil => exact SA.zero
  | cons x l ih => exact (sa_integrandWord hF _ _).add ih

lemma sa_bary : SA ∅ (Betti.bary (n := n)) := by
  refine SA.sub (SA.pi ?_) (SA.pi ?_)
  · intro i; cases i using Fin.cases <;> simp <;> sadef
  · intro i; cases i using Fin.lastCases <;> simp <;> sadef

lemma sa_ordered : SA ∅ (fun t => t ∈ ordered n) := by
  simp only [ordered, Set.mem_ofPred, Antitone, Set.mem_Icc]
  sadef

variable [SA.QE]
open Analytic Simplicial

lemma integrate_mem_periodRing [IsAffine X.X]
    {s : C(simplex n, X.pt (Sp.pt σ))} (hs : NashSimplex ∅ s) (a : (cx X).E (n : ℤ)) :
    Form.integrate (⟨s, hs.smooth⟩ : (smoothSing (X.pt (Sp.pt σ))) _⦋n⦌)
      (asForm σ a) ∈ periodRing := by
  obtain ⟨l, hl, rfl⟩ := NForms.mk_surj X a
  obtain ⟨f, hf, he⟩ := hs
  obtain ⟨hv, he⟩ := he.viaBary_spec
  rw [integrate_asForm_mk σ (viaBary f) l hl _ hv he,
    ← integral_indicator (measurableSet_ordered n)]
  refine integral_mem_periodRing ?_ ((integrable_indicator_iff (measurableSet_ordered n)).mpr
    (integrableOn_integrand σ _ l hl hv))
  classical
  exact sa_ordered.ite (sa_integrand (hf.comp (SA.pi fun i => (sa_bary.app i).ofReal)) _) SA.zero

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm

theorem CellReverse.assemblyStep [Comparison] [Frames.PeriodBC] [Refine.SmoothAffineResolution] :
    CellReverse where
  mem {K} _ _ _ {s X i n} _ _ r a b := by
    let t : K →ₐ[ℚ] ℂ := { s with commutes' := fun q => by simp }
    have hs : SA.Const ∅ (Sp.pt s) :=
      SA.sp_pt_const fun x => SA.complex_alg
        (((Algebra.IsAlgebraic.isAlgebraic x).isIntegral.map t).isAlgebraic)
    obtain ⟨A, f, ha, hm, hb⟩ := Refine.SmoothAffineResolution.resolve X i
    obtain ⟨c, hc⟩ := PeriodFormula.exists_valid hs hm f (hb _ ℚ _ le_rfl).1 r.b a
    obtain ⟨w, hw⟩ := (A.fromForms_bijective s hm ha i).2 (pullD i f (r.d b))
    obtain ⟨z, hz, rfl⟩ := Cx.cl_surj w
    rw [Frames.period_inv_apply, Frames.bcBasis, hc.formula hm _ hz hw.symm]
    refine sum_mem fun g _ => mul_mem (by simpa using periodRing.algebraMap_mem (c g)) ?_
    exact integrate_mem_periodRing g.s.property _

end OAI.NumberTheory.Transcendence.KZ
