module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtD
public import OAI.NumberTheory.Transcendence.Geo.Kahler.TangentStar
public import OAI.NumberTheory.Transcendence.Geo.Kahler.ChartFourier
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
# Integration on complex vector spaces

Use any paired real basis b (interleaving vᵢ, ivᵢ). The local integral
over U evaluates forms on b and integrates against Lebesgue measure in b.
We prove the change of charts and Stokes formulas needed on manifolds.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Module Ext
open scoped ComplexConjugate ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F]


open Set Function MeasureTheory Filter Topology
open scoped ContDiff

variable {m n : ℕ}

/-! ### Paired bases -/

lemma exists_paired (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [FiniteDimensional ℝ E] :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, Paired b := by
  rw [real_dim, mul_comm]
  have : FiniteDimensional ℂ E := .of_restrictScalars_finite ℝ _ _
  let c := finBasis ℂ E
  refine ⟨(Complex.basisOneI.smulTower' c).reindex finProdFinEquiv, ?_⟩
  intro i j hi hj
  have h1 : i.divNat = j.divNat := Fin.ext (show i.val/2 = j.val/2 by omega)
  have h2 : i.modNat = 0 := Fin.ext hi
  have h3 : j.modNat = 1 := Fin.ext (show j.val%2 = 1 by omega)
  simp [Basis.reindex_apply, Basis.smulTower'_apply, finProdFinEquiv, h1, h2, h3, J_apply]

variable {b : Basis (Fin m) ℝ E} {c : Basis (Fin m) ℝ F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma map_J_of_paired (g : E →L[ℝ] F) (hg : ∀ i, g (b i) = c i)
    (hb : Paired b) (hc : Paired c) (x : E) :
    g (J x) = J (g x) := by
  induction x using basis_induction b with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul r x hx => simp [hx]
  | basis i =>
    rw [hg]
    by_cases hi : i.val % 2 = 0
    · have hd := finrank_eq_card_basis b
      rw [real_dim, Fintype.card_fin] at hd
      let j : Fin m := ⟨i.val+1, by omega⟩
      rw [← hb i j hi rfl, ← hc i j hi rfl, hg]
    · let j : Fin m := ⟨i.val-1, by omega⟩
      have hj : j.val % 2 = 0 := by dsimp [j]; omega
      have hji : j.val+1=i.val := by dsimp [j]; omega
      rw [hb j i hj hji, hc j i hj hji, J_J, J_J, map_neg, hg]

omit [FiniteDimensional ℝ E] in
private lemma nonneg_det (g : E →L[ℝ] E) (hg : ∀ x, g (J x) = J (g x)) :
    0 ≤ g.det := by
  have hs (r : ℝ) (x : E) : (r:ℂ) • x = r • x := algebraMap_smul ℂ r x
  let f : E →ₗ[ℂ] E :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun z v => by
        rw [RingHom.id_apply, ← Complex.re_add_im z, add_smul, add_smul, mul_smul,
          mul_smul, hs, hs, hs, hs, map_add, map_smul, map_smul, ← J_apply, hg, J_apply] }
  change 0 ≤ LinearMap.det (f.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  exact Complex.normSq_nonneg _

/-! ### Local integral -/

def coords (b : Basis (Fin m) ℝ E) : E ≃L[ℝ] (Fin m → ℝ) :=
  b.equivFun.toContinuousLinearEquiv

omit [NormedSpace ℂ E] in
lemma coords_basis (b : Basis (Fin m) ℝ E) (i : Fin m) :
    coords b (b i) = Pi.single i 1 := by
  ext j
  change b.equivFun (b i) j = _
  simp [Pi.single_apply, eq_comm]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {s : Set E}

@[expose] def localIntegral (b : Basis (Fin m) ℝ E) (s : Set E) (a : E → Ext E) : ℂ :=
  ∫ x in s, eval b (a x) ∂(coordMeasure (coords b))

private lemma change_self (b : Basis (Fin m) ℝ E) (hs : MeasurableSet s)
    {f : E → E} {f' : E → E →L[ℝ] E}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hc : ∀ x ∈ s, ∀ v, f' x (J v) = J (f' x v))
    (hi : InjOn f s)
    (a : E → Ext E) :
    localIntegral b (f '' s) a = localIntegral b s (fun x => pull (f' x) (a (f x))) := by
  unfold localIntegral
  rw [integral_image_eq_integral_abs_det_fderiv_smul _ hs hf hi]
  refine setIntegral_congr_fun hs fun x hx => ?_
  rw [abs_of_nonneg (nonneg_det _ (hc x hx)), eval_pull]
  rw [eval_in_basis b (fun i => f' x (b i))]
  rw [show (fun i => f' x (b i)) = (f' x).toLinearMap ∘ b from rfl,
    b.det_comp, b.det_self, mul_one]

lemma localIntegral_change (hb : Paired b) (hc : Paired c)
    (hs : MeasurableSet s)
    {f : E → F} {f' : E → E →L[ℝ] F}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hJ : ∀ x ∈ s, ∀ v, f' x (J v) = J (f' x v))
    (hi : InjOn f s)
    (a : F → Ext F) :
    localIntegral c (f '' s) a = localIntegral b s (fun x => pull (f' x) (a (f x))) := by
  let g := (coords b).trans (coords c).symm
  let h : F →L[ℝ] E := g.symm
  have hg (i : Fin m) : g (b i) = c i := by
    apply (coords c).injective
    simp [g, coords_basis]
  have hh (i : Fin m) : h (c i) = b i := by rw [← hg]; exact g.symm_apply_apply _
  have hm : MeasurePreserving g (coordMeasure (coords b)) (coordMeasure (coords c)) :=
    (MeasurePreserving.symm (coords c).toHomeomorph.toMeasurableEquiv
      (measurePreserving_coords (coords c))).comp (measurePreserving_coords (coords b))
  have he : g ⁻¹' (f '' s) = (h ∘ f) '' s := by
    ext x
    constructor
    · rintro ⟨y,hy,ey⟩
      exact ⟨y,hy, by rw [comp_apply, ey]; exact g.symm_apply_apply _⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,(g.apply_symm_apply _).symm⟩
  let p := g.toContinuousLinearMap
  have pg (i : Fin m) : p (b i) = c i := hg i
  calc
    _ = localIntegral b ((h ∘ f) '' s) (fun y => pull p (a (g y))) := by
      unfold localIntegral
      rw [← hm.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding, he]
      simp only [eval_pull, pg]
    _ = localIntegral b s (fun x =>
          pull (h.comp (f' x)) (pull p (a (g (h (f x)))))) := by
      refine change_self b hs (fun x hx =>
        h.hasFDerivAt.comp_hasFDerivWithinAt x (hf x hx)) ?_ ?_ (fun y => pull p (a (g y)))
      · intro x hx v
        change h (f' x (J v)) = _
        rw [hJ x hx, map_J_of_paired h hh hc hb]
        rfl
      · exact fun _ hx _ hy eq => hi hx hy (g.symm.injective eq)
    _ = _ := by
      congr 1
      funext x
      rw [show g (h (f x)) = f x from g.apply_symm_apply _,
        ← AlgHom.comp_apply, ← pull_comp,
        show p.comp (h.comp (f' x)) = f' x from
          ContinuousLinearMap.ext fun _ => g.apply_symm_apply _]

/-! ### Stokes -/

omit [NormedSpace ℂ E] in
private lemma stokes_full (b : Basis (Fin m) ℝ E) {a : E → Ext E}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∫ x, eval b (d a x) ∂(coordMeasure (coords b)) = 0 := by
  let μ := coordMeasure (coords b)
  have hi : Integrable a μ := ha.continuous.integrable_of_hasCompactSupport hc
  have hd : Integrable (fderiv ℝ a) μ :=
    (ha.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  have hz : ∫ x, fderiv ℝ a x ∂μ = 0 := by
    ext v
    let L := ContinuousLinearMap.apply ℝ (Ext E) v
    have hv : Integrable (fun x => fderiv ℝ a x v) μ := L.integrable_comp hd
    change L _ = 0
    rw [← L.integral_comp_comm hd]
    change ∫ x, fderiv ℝ a x v ∂μ = 0
    simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := μ) (f := fun _ => (1:ℝ)) (g := a) (v := v)
      (by simp) (by simpa) (by simpa)
      (fun _ _ => differentiableAt_const _) (fun _ _ => ha.differentiable (by simp) _)
  let M := asCLM ((Ext.eval b).comp symbol)
  have hm : ∫ x, M (fderiv ℝ a x) ∂μ = 0 := by
    rw [M.integral_comp_comm hd, hz, map_zero]
  simpa only [M, asCLM_apply, LinearMap.comp_apply, d] using hm

omit [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E] in
private lemma extend
    {U K : Set E} (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {a : E → Ext E} (ha : ContDiffOn ℝ ∞ a U) (hz : ∀ x ∈ U, x ∉ K → a x = 0) :
    ∃ f, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x ∈ U, f =ᶠ[𝓝 x] a) ∧ (∀ x ∉ K, f =ᶠ[𝓝 x] fun _ => 0) := by
  let f := U.indicator a
  have hi (x) (hx : x ∈ U) : f =ᶠ[𝓝 x] a :=
    eventually_of_mem (ho.mem_nhds hx) fun _ hy => indicator_of_mem hy _
  have h0 (y) (hy : y ∉ K) : f y = 0 := by
    by_cases hu : y ∈ U
    · exact (indicator_of_mem hu _).trans (hz y hu hy)
    · exact indicator_of_notMem hu _
  have he (x) (hx : x ∉ K) : f =ᶠ[𝓝 x] fun _ => 0 :=
    eventually_of_mem (hk.isClosed.isOpen_compl.mem_nhds hx) h0
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ K
    · exact (ha.contDiffAt (ho.mem_nhds (hs hx))).congr_of_eventuallyEq (hi _ (hs hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (he x hx)
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hk
    (fun x hx => by_contra fun hn => hx (h0 x hn))
  exact ⟨f, hf, hc, hi, he⟩

omit [NormedSpace ℂ E] in
lemma localIntegral_stokes (b : Basis (Fin m) ℝ E)
    {U K : Set E} (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {a : E → Ext E} (ha : ContDiffOn ℝ ∞ a U) (hz : ∀ x ∈ U, x ∉ K → a x = 0) :
    localIntegral b K (d a) = 0 := by
  obtain ⟨f,hf,hc,hi,he⟩ := extend ho hk hs ha hz
  have he' : localIntegral b K (d a) = localIntegral b K (d f) :=
    setIntegral_congr_fun hk.measurableSet (fun x hx => by rw [d_congr (hi x (hs hx))])
  rw [he', localIntegral, setIntegral_eq_integral_of_forall_compl_eq_zero,
    stokes_full b hf hc]
  intro x hx
  rw [d_congr (he x hx), d_const, map_zero]

omit [NormedSpace ℂ E] [BorelSpace E] in
lemma localIntegral_nonneg (hs : MeasurableSet s) {a : E → Ext E}
    (h : ∀ x ∈ s, 0 ≤ eval b (a x)) :
    0 ≤ localIntegral b s a :=
  integral_nonneg_of_ae ((ae_restrict_iff' hs).mpr (Eventually.of_forall h))

omit [NormedSpace ℂ E] in
lemma localIntegral_pos
    {U K : Set E} (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {a : E → Ext E} (ha : ContDiffOn ℝ ∞ a U) (hz : ∀ x ∈ U, x ∉ K → a x = 0)
    (hn : ∀ x ∈ U, 0 ≤ eval b (a x)) (hp : ∃ x ∈ U, 0 < eval b (a x)) :
    0 < localIntegral b K a := by
  refine ⟨?_, (localIntegral_nonneg hk.measurableSet (fun _ hx => hn _ (hs hx))).2⟩
  obtain ⟨f,hf,hc,hi,he⟩ := extend ho hk hs ha hz
  obtain ⟨x,hx,hx'⟩ := hp
  let g y := Ext.eval b (f y)
  let μ := coordMeasure (coords b)
  have hg : Continuous g :=
    (Ext.eval b).continuous_of_finiteDimensional.comp hf.continuous
  have hg0 (y) (hy : y ∉ K) : g y = 0 := by
    dsimp [g]
    rw [(he y hy).eq_of_nhds, map_zero]
  have hg' : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (hc.comp_left (map_zero _))
  have eq : localIntegral b K a = ∫ y, g y ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg0]
    exact setIntegral_congr_fun hk.measurableSet fun y hy => by rw [← (hi y (hs hy)).eq_of_nhds]
  change 0 < RCLike.re (localIntegral b K a)
  rw [eq, ← integral_re hg']
  have hpos : 0 < g x := by dsimp [g]; rw [(hi x hx).eq_of_nhds]; exact hx'
  refine integral_pos_of_integrable_nonneg_nonzero (RCLike.continuous_re.comp hg) hg'.re
    (fun y => ?_) hpos.1.ne'
  change 0 ≤ (g y).re
  by_cases hy : y ∈ K
  · dsimp [g]; rw [(hi y (hs hy)).eq_of_nhds]; exact (hn _ (hs hy)).1
  · simp [hg0 y hy]

end OAI.NumberTheory.Transcendence.Analytic.Kahler
