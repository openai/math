module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Holomorphic implies analytic in several variables

For a map from a finite-dimensional complex normed space into a complex Banach space,
analyticity at a point is equivalent to differentiability on a neighborhood (`analyticAt_iff`).
Also give criteria via separate differentiability (with continuity), and via a separating
family of linear probes on the target, e.g., point evaluations on a function space.

Idea: induct over the source coordinates, using one-variable Cauchy in the last coordinate;
the value in the interior depends jointly analytically on the coordinate and the boundary
data (in the uniform norm). Apply induction to show analytic dependence of that boundary data
on the preceding coordinates; use probes at each step so the Cauchy formula holds.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Metric Filter
open scoped Topology

variable {X Y E F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

section Boundary
/-! Cauchy reconstruction operator: linear in the boundary values and
analytic in the point. -/

abbrev Bdy (r : ℝ) := ↥(sphere (0 : ℂ) r)
variable {r : ℝ}

open Classical in
def extBdy (g : C(Bdy r, E)) (z : ℂ) : E :=
  if h : z ∈ sphere 0 r then g ⟨z, h⟩ else 0

omit [NormedSpace ℂ E] in
lemma extBdy_eq (g : C(Bdy r, E)) {z : ℂ} (hz : z ∈ sphere 0 r) :
    extBdy g z = g ⟨z, hz⟩ := dite_eq_left hz

omit [NormedSpace ℂ E] in
lemma circleInt_extBdy (hr : 0 ≤ r) (g : C(Bdy r, E)) :
    CircleIntegrable (extBdy g) 0 r := by
  apply ContinuousOn.circleIntegrable hr
  rw [continuousOn_iff_continuous_domRestrict]
  exact g.continuous.congr fun z ↦ (extBdy_eq g z.property).symm

open circleIntegral in
def bdyCLM (hr : 0 ≤ r) : C(Bdy r, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ circleIntegral (extBdy g) 0 r
      map_add' := by
        intro g h
        rw [← integral_add (circleInt_extBdy hr g) (circleInt_extBdy hr h)]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl
      map_smul' := by
        intro c g
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl }
    (2 * Real.pi * r)
    (fun g ↦ norm_integral_le_of_norm_le_const hr (fun z hz ↦ by
      rw [extBdy_eq _ hz]
      apply g.norm_coe_le_norm))

def denom (r : ℝ) (w : ℂ) : C(Bdy r, ℂ) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(Bdy r, ℂ)) - w • 1

lemma denom_apply (w : ℂ) (z : Bdy r) : denom r w z = z.val - w := by
  change z.val - w * 1 = z.val - w
  rw [mul_one]

lemma denom_isUnit {w : ℂ} (hw : w ∈ ball 0 r) : IsUnit (denom r w) := by
  have h (z : Bdy r) : denom r w z ≠ 0 := by
    rw [denom_apply, sub_ne_zero]
    rintro rfl
    exact (mem_ball.1 hw).ne z.property
  refine IsUnit.of_mul_eq_one ⟨_, (denom r w).continuous.inv₀ h⟩ ?_
  exact ContinuousMap.ext fun z ↦ mul_inv_cancel₀ (h z)

lemma inverse_denom_apply {w : ℂ} (hw : w ∈ ball 0 r) (z : Bdy r) :
    Ring.inverse (denom r w) z = (z.val - w)⁻¹ := by
  rw [← denom_apply]
  symm
  apply inv_eq_of_mul_eq_one_right
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (denom_isUnit hw)) z

def reconstruct (hr : 0 ≤ r) (w : ℂ) (g : C(Bdy r, E)) : E :=
  (2 * Real.pi * Complex.I)⁻¹ • bdyCLM hr (Ring.inverse (denom r w) • g)

lemma analytic_reconstruct (hr : 0 ≤ r) {y : Y}
    {w : Y → ℂ} {g : Y → C(Bdy r, E)}
    (hw : w y ∈ ball 0 r) (hwa : AnalyticAt ℂ w y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun t ↦ reconstruct hr (w t) (g t)) y := by
  have : IsScalarTower ℂ C(Bdy r, ℂ) C(Bdy r, E) :=
    ⟨fun c a b ↦ ContinuousMap.ext fun z ↦ smul_assoc c (a z) (b z)⟩
  have : IsBoundedSMul C(Bdy r, ℂ) C(Bdy r, E) :=
    IsBoundedSMul.of_norm_smul_le fun a b ↦
      ((a • b).norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun z ↦
        (norm_smul_le (a z) (b z)).trans (mul_le_mul
          (a.norm_coe_le_norm z) (b.norm_coe_le_norm z) (norm_nonneg _) (norm_nonneg _))
  have hd : AnalyticAt ℂ (fun t ↦ denom r (w t)) y :=
    analyticAt_const.sub (hwa.smul analyticAt_const)
  have hi : AnalyticAt ℂ Ring.inverse (denom r (w y)) :=
    analyticAt_inverse (denom_isUnit hw).unit
  unfold reconstruct
  exact analyticAt_const.smul <|
    ((bdyCLM (E := E) hr).analyticAt _).comp ((hi.comp_of_eq hd rfl).smul hg)

variable [CompleteSpace E] [CompleteSpace F]

lemma map_circleIntegral_aux (L : E →L[ℂ] F) {c : ℂ} {g : ℂ → E}
    (hg : CircleIntegrable g c r) :
    L (circleIntegral g c r) = circleIntegral (fun z ↦ L (g z)) c r := by
  simpa only [circleIntegral, map_smul] using (L.intervalIntegral_comp_comm hg.out).symm

lemma map_reconstruct (hr : 0 ≤ r) {w : ℂ} (hw : w ∈ ball 0 r)
    (L : E →L[ℂ] F) {g : C(Bdy r, E)} {f : ℂ → F}
    (he : ∀ z : Bdy r, L (g z) = f z.val)
    (hd : DifferentiableOn ℂ f (closedBall 0 r)) :
    L (reconstruct hr w g) = f w := by
  have h : L (bdyCLM hr (Ring.inverse (denom r w) • g)) =
      circleIntegral (fun z ↦ (z - w)⁻¹ • f z) 0 r := by
    refine (map_circleIntegral_aux L (circleInt_extBdy hr _)).trans ?_
    refine circleIntegral.integral_congr hr fun z hz ↦ ?_
    rw [extBdy_eq _ hz]
    change L (Ring.inverse (denom r w) ⟨z, hz⟩ • g ⟨z, hz⟩) = _
    rw [map_smul, inverse_denom_apply hw, he]
  rw [reconstruct, map_smul, h, hd.circleIntegral_sub_inv_smul hw,
    inv_smul_smul₀ Complex.two_pi_I_ne_zero]

end Boundary

lemma line_shift {f : X → E} (v : X) (x : X) (z : ℂ) :
    DifferentiableAt ℂ (fun t : ℂ ↦ f (x + t • v)) z ↔
      LineDifferentiableAt ℂ f (x + z • v) v := by
  rw [differentiableAt_iff_comp_const_add (b := z), neg_add_cancel]
  simp only [LineDifferentiableAt, add_smul, add_assoc]

lemma line_translate {f : X → E} {x d v : X} (h : LineDifferentiableAt ℂ f (x + d) v) :
    LineDifferentiableAt ℂ (fun q ↦ f (q + d)) x v := by
  simpa only [LineDifferentiableAt, add_right_comm x _ d] using h

lemma exists_box {x : X} {U : Set X} (hU : U ∈ 𝓝 x) (d : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, q + z • d ∈ U := by
  have ht : Tendsto (fun p : X × ℂ ↦ p.1 + p.2 • d) (𝓝 (x, 0)) (𝓝 x) := by
    refine Continuous.tendsto' ?_ _ _ (by simp)
    fun_prop
  obtain ⟨V, W, hV, hx, hW, h0, hs⟩ := mem_nhds_prod_iff'.mp (ht hU)
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds h0)
  exact ⟨V, hV, hx, r, hr, fun q hq z hz ↦ @hs (q,z) ⟨hq, hrW hz⟩⟩

omit [NormedSpace ℂ E] in
lemma exists_boundary {f : X → E} {U V : Set X} {d : X} {r : ℝ}
    (hf : ContinuousOn f U)
    (hbox : ∀ q ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, q + z • d ∈ U) :
    ∃ g : X → C(Bdy r, E), ContinuousOn g V ∧
      ∀ q ∈ V, ∀ z : Bdy r, g q z = f (q + z.val • d) := by
  refine ⟨fun q ↦ ContinuousMap.mkD (fun z ↦ f (q + z.val • d)) 0,
    ContinuousMap.continuousOn_mkD_of_uncurry _ _ ?_, ?_⟩
  · exact hf.comp
      (continuous_fst.add ((continuous_subtype_val.comp continuous_snd).smul
        continuous_const)).continuousOn
      (fun p hp ↦ hbox _ hp.1 _ (sphere_subset_closedBall p.2.property))
  · intro q hq z
    apply ContinuousMap.mkD_apply_of_continuous
    exact hf.comp_continuous (continuous_const.add (continuous_subtype_val.smul continuous_const))
      (fun t ↦ hbox _ hq _ (sphere_subset_closedBall t.property))

variable [CompleteSpace E] [CompleteSpace F]

/-- With continuity and separate holomorphy (tested by a separating family `P`) in
finitely many directions, restriction to their span is analytic. -/
lemma analytic_shift {ι κ : Type*}
    {v : ι → X} {s : Finset ι} {x : X} {y : Y} {w : ι → Y → ℂ}
    (hw : ∀ i, AnalyticAt ℂ (w i) y) (hwy : ∀ i, w i y = 0)
    {f : X → E} {U : Set X} (hU : U ∈ 𝓝 x) (hf : ContinuousOn f U)
    (P : κ → E →L[ℂ] F) (sep : ∀ a b, (∀ k, P k a = P k b) → a = b)
    (hd : ∀ q ∈ U, ∀ i ∈ s, ∀ k, LineDifferentiableAt ℂ (P k ∘ f) q (v i)) :
    AnalyticAt ℂ (fun t ↦ f (x + ∑ i ∈ s, w i t • v i)) y := by
  classical
  induction s using Finset.induction_on generalizing E U κ with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | @insert i s his ih =>
    -- Isolate the coordinate i.
    obtain ⟨V, hV, hx, r, hr, hbox⟩ := exists_box hU (v i)
    obtain ⟨g, hg, he⟩ := exists_boundary hf hbox
    let Q (p : κ × Bdy r) := (P p.1).comp (ContinuousMap.evalCLM ℂ p.2)
    let u (t : Y) := x + ∑ j ∈ s, w j t • v j
    have hgu : AnalyticAt ℂ (fun t ↦ g (u t)) y := by
      -- Induction with boundary probes.
      refine ih (hV.mem_nhds hx) hg Q ?_ ?_
      · exact fun a b h ↦ ContinuousMap.ext fun z ↦ sep _ _ fun k ↦ h (k,z)
      · rintro q hq j hj ⟨k,z⟩
        have h := hd _ (hbox q hq _ (sphere_subset_closedBall z.property)) j
          (Finset.mem_insert_of_mem hj) k
        refine (line_translate h).congr_of_eventuallyEq ?_
        filter_upwards [hV.mem_nhds hq] with t ht
        exact congrArg (P k) (he _ ht z)
    -- Evaluate via Cauchy.
    have hiy : w i y ∈ ball 0 r := hwy i ▸ mem_ball_self hr
    have hu : ContinuousAt u y := by
      have hwc := fun i ↦ (hw i).continuousAt
      unfold u
      fun_prop
    have huy : u y ∈ V := by simpa [u, hwy] using hx
    refine (analytic_reconstruct hr.le hiy (hw i) hgu).congr ?_
    filter_upwards [hu (hV.mem_nhds huy), (hw i).continuousAt (isOpen_ball.mem_nhds hiy)]
      with t hut ht
    rw [Finset.sum_insert his, add_comm (w i t • v i), ← add_assoc]
    refine sep _ _ fun k ↦ map_reconstruct hr.le ht (P k)
      (f := fun z ↦ P k (f (u t + z • v i))) (fun z ↦ congrArg (P k) (he _ hut z)) ?_
    intro z hz
    exact ((line_shift _ _ _).mpr
      (hd _ (hbox _ hut z hz) _ (Finset.mem_insert_self ..) k)).differentiableWithinAt

public section

variable [FiniteDimensional ℂ X] {f : X → E} {x : X} {ι κ : Type*}

/-- A continuous function on a neighborhood, which is separately holomorphic along
each coordinate there after testing by a separating family, is analytic at the point. -/
theorem analyticAt_of_probe_basis [Finite ι] (b : Module.Basis ι ℂ X)
    (P : κ → E →L[ℂ] F) (sep : ∀ a c, (∀ k, P k a = P k c) → a = c)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
      ∀ i k, LineDifferentiableAt ℂ (P k ∘ f) y (b i)) :
    AnalyticAt ℂ f x := by
  let := Fintype.ofFinite ι
  obtain ⟨U, hU, h⟩ := eventually_iff_exists_mem.mp h
  let w (i : ι) (t : X) := b.coord i (t - x)
  have hw (i : ι) : AnalyticAt ℂ (w i) x :=
    ((b.coord i).toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  refine (analytic_shift (s := Finset.univ) (v := b) hw (by simp [w]) hU
    (fun y hy ↦ (h y hy).1.continuousWithinAt) P sep (fun y hy i _ ↦ (h y hy).2 i)).congr ?_
  exact Eventually.of_forall fun t ↦ by
    simp only [w, Module.Basis.coord_apply, b.sum_repr, add_sub_cancel]

theorem analyticAt_of_basis [Finite ι] (b : Module.Basis ι ℂ X)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ i, LineDifferentiableAt ℂ f y (b i)) :
    AnalyticAt ℂ f x :=
  analyticAt_of_probe_basis b (fun _ : Unit ↦ .id ℂ E)
    (fun _ _ he ↦ he ()) (h.mono fun _ hy ↦ ⟨hy.1, fun i _ ↦ hy.2 i⟩)

theorem analyticAt_of_lines
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ v, LineDifferentiableAt ℂ f y v) :
    AnalyticAt ℂ f x :=
  analyticAt_of_basis (Module.finBasis ℂ X) (h.mono fun _ hy ↦ ⟨hy.1, fun _ ↦ hy.2 _⟩)

theorem analyticAt_iff :
    AnalyticAt ℂ f x ↔ ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y :=
  ⟨fun h ↦ h.eventually_analyticAt.mono (fun _ ↦ AnalyticAt.differentiableAt),
   fun h ↦ analyticAt_of_lines (h.mono fun _ hy ↦
     ⟨hy.continuousAt, fun _ ↦ hy.lineDifferentiableAt⟩)⟩

theorem analyticOnNhd_iff {s : Set X} (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s ↔ DifferentiableOn ℂ f s :=
  ⟨AnalyticOnNhd.differentiableOn, fun h _ hx ↦
    analyticAt_iff.2 (mem_of_superset (hs.mem_nhds hx) fun _ hy ↦
      h.differentiableAt (hs.mem_nhds hy))⟩

/-- Analyticity detected by separating probes (with continuity). -/
theorem analyticAt_iff_probe
    (P : κ → E →L[ℂ] F) (sep : ∀ a c, (∀ k, P k a = P k c) → a = c) :
    AnalyticAt ℂ f x ↔ ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ k, AnalyticAt ℂ (P k ∘ f) y :=
  ⟨fun h ↦ h.eventually_analyticAt.mono fun _ hy ↦
    ⟨hy.continuousAt, fun k ↦ ((P k).analyticAt _).comp hy⟩,
   fun h ↦ analyticAt_of_probe_basis (Module.finBasis ℂ X) P sep (h.mono fun _ hy ↦
     ⟨hy.1, fun _ k ↦ (hy.2 k).differentiableAt.lineDifferentiableAt⟩)⟩

/-- To prove analyticity into `C(K,E)` with `K` compact it suffices to prove continuity
and analyticity of each evaluation, on a common neighborhood. -/
theorem analyticAt_continuousMap_iff
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {g : X → C(K, E)} :
    AnalyticAt ℂ g x ↔ ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧
      ∀ k : K, AnalyticAt ℂ (fun z ↦ g z k) y :=
  analyticAt_iff_probe (f := g) (F := E) (κ := K) (x := x)
    (ContinuousMap.evalCLM ℂ) (fun _ _ h ↦ ContinuousMap.ext h)

/-- Separate differentiability in each coordinate, with continuity. -/
theorem analyticAt_pi_domain [Fintype ι] [DecidableEq ι]
    {g : (ι → ℂ) → E} {x : ι → ℂ}
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧
      ∀ i, DifferentiableAt ℂ (fun z ↦ g (Function.update y i z)) (y i)) :
    AnalyticAt ℂ g x := by
  refine analyticAt_of_basis (Pi.basisFun ℂ ι) (h.mono fun y hy ↦ ⟨hy.1, fun i ↦ ?_⟩)
  have hd := hy.2 i
  rw [differentiableAt_iff_comp_const_add (b := y i), neg_add_cancel] at hd
  rw [Pi.basisFun_apply]
  have he (z : ℂ) : Function.update y i (y i + z) = y + z • Pi.single i (1 : ℂ) := by
    funext j
    obtain rfl | hn := eq_or_ne j i
    · simp
    · simp [hn]
  simp only [he] at hd
  exact hd

theorem analyticAt_prod_domain [FiniteDimensional ℂ Y] {g : X × Y → E} {x : X × Y}
    (h : ∀ᶠ p in 𝓝 x, ContinuousAt g p ∧
      DifferentiableAt ℂ (fun z ↦ g (z, p.2)) p.1 ∧ DifferentiableAt ℂ (fun z ↦ g (p.1, z)) p.2) :
    AnalyticAt ℂ g x := by
  let b := Module.finBasis ℂ X
  let c := Module.finBasis ℂ Y
  refine analyticAt_of_basis (b.prod c) (h.mono fun p hp ↦ ⟨hp.1, fun i ↦ ?_⟩)
  rw [Module.Basis.prod_apply]
  cases i with
  | inl i =>
    change DifferentiableAt ℂ (fun z : ℂ ↦ g (p.1 + z • b i, p.2 + z • 0)) 0
    simp only [smul_zero, add_zero]
    exact hp.2.1.lineDifferentiableAt (v := b i)
  | inr i =>
    change DifferentiableAt ℂ (fun z : ℂ ↦ g (p.1 + z • 0, p.2 + z • c i)) 0
    simp only [smul_zero, add_zero]
    exact hp.2.2.lineDifferentiableAt (v := c i)

end

end OAI.NumberTheory.Transcendence.Analytic
