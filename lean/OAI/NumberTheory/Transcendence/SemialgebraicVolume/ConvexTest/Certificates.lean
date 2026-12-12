module

public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest.Atoms
public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import OAI.NumberTheory.Transcendence.SemialgebraicVolume.RealBoxes
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Geometry and certificate for the convex normal form

A height is certified by a complex function (providing the
height as its real part; function holomorphic near the product
and having semialgebraic graph in real coordinates);
see `Guard` and `AllHeights` below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest

open Set MeasureTheory

section Calc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x v : E} {s : ℝ}

/-- Second derivative along a line. -/
def second (f : E → ℝ) (x v : E) : ℝ :=
  iteratedDeriv 2 (fun a : ℝ => f (x + a • v)) 0

lemma second_line (h : AnalyticAt ℝ f (x + s • v)) :
    iteratedDeriv 2 (fun a : ℝ => f (x + a • v)) s =
      fderiv ℝ (fderiv ℝ f) (x + s • v) v v := by
  let l (a : ℝ) := x + a • v
  have d : deriv l = fun _ => v := funext fun a => by
    simpa only [one_smul] using (((hasDerivAt_id' a).smul_const v).const_add x).deriv
  have d2 : iteratedDeriv 2 l s = 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one, d]; simp
  change iteratedDeriv 2 (f ∘ l) s = _
  rw [iteratedDeriv_vcomp_two (f := l) h.contDiffAt (by unfold l; fun_prop),
    iteratedFDeriv_two_apply, d2, d, map_zero, add_zero]

lemma second_eq (h : AnalyticAt ℝ f x) (v : E) :
    second f x v = fderiv ℝ (fderiv ℝ f) x v v := by
  rw [second, second_line (by simpa using h), zero_smul, add_zero]

lemma concave_of_hessian {D : Set E} (hD : Convex ℝ D) (ha : AnalyticOnNhd ℝ f D)
    (h : ∀ x ∈ D, ∀ v, fderiv ℝ (fderiv ℝ f) x v v ≤ 0) :
    ConcaveOn ℝ D f := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b a0 b0 e
  let l (t : ℝ) := x + t • (y - x)
  have eq (t : ℝ) : l t = AffineMap.lineMap x y t :=
    (add_comm _ _).trans (AffineMap.lineMap_apply x y t).symm
  have m : MapsTo l (Icc 0 1) D := (funext eq) ▸ hD.mapsTo_lineMap hx hy
  have c := ha.comp (fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)) m
  have cl : ConcaveOn ℝ (Icc 0 1) (f ∘ l) := by
    refine concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
      (fun _ ht => (c _ ht).differentiableAt.differentiableWithinAt)
      (fun _ ht => (c _ ht).deriv.differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [← iteratedDeriv_eq_iterate]
    exact (second_line (ha _ (m ht))).trans_le (h _ (m ht) _)
  have w := cl.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) a0 b0 e
  simp only [Function.comp_apply, eq, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, mul_zero, zero_add, smul_eq_mul, mul_one] at w
  rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] at w
  exact w

end Calc

variable {p k d : ℕ}

/-- Bounds on a height slice, tested with lines. -/
def TestBounds (f : Vec d → ℝ) : Prop :=
  ∀ t ∈ Icc 0 1, 1/4 < f t ∧ f t < 3/4 ∧
    ∀ v, second f t v ≤ -(∑ i, v i ^ 2) / d

/-- The body of a slice. -/
def region (f : Vec d → ℝ) : Set (Vec d × ℝ) :=
  {x | x.1 ∈ Icc 0 1 ∧ x.2 ∈ Icc 0 1 ∧ x.2 ≤ f x.1}

section Slice

variable {f : Vec d → ℝ} (ha : AnalyticOnNhd ℝ f (Icc 0 1)) (b : TestBounds f)

include ha in
lemma regular : Regular f :=
  fun _ hx => ⟨(ha _ hx).eventually_analyticAt.mono
      (fun _ h => h.differentiableAt.hasFDerivAt),
    (ha _ hx).fderiv.differentiableAt.hasFDerivAt,
    ((ha _ hx).contDiffAt.isSymmSndFDerivAt le_top).eq⟩

include ha b in
lemma bounds_of_test : bounds f := by
  intro t ht
  simpa only [second_eq (ha _ ht)] using b t ht

include ha in
lemma compact : IsCompact (region f) := by
  have c : IsCompact ((Icc 0 1 : Set (Vec d)) ×ˢ (Icc 0 1 : Set ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  have e : region f = (Icc 0 1 ×ˢ Icc 0 1) ∩
      ((fun x => (x.2, f x.1)) ⁻¹' {y : ℝ × ℝ | y.1 ≤ y.2}) :=
    ext fun _ => and_assoc.symm
  rw [e]
  refine c.of_isClosed_subset ?_ inter_subset_left
  exact ContinuousOn.preimage_isClosed_of_isClosed
    (continuousOn_snd.prodMk (ha.continuousOn.comp continuousOn_fst (fun _ h => h.1)))
    c.isClosed (isClosed_le continuous_fst continuous_snd)

include ha b in
lemma convex : Convex ℝ (region f) := by
  have c := concave_of_hessian (convex_Icc _ _) ha
    (fun t ht v => ((bounds_of_test ha b t ht).2.2 v).trans
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)))
  have e : region f =
      {x | x.1 ∈ Icc 0 1 ∧ x.2 ≤ f x.1} ∩ (univ ×ˢ Icc 0 1) := by
    ext; simp [region, and_assoc, and_comm, and_left_comm]
  rw [e]
  exact c.convex_hypograph.inter (convex_univ.prod (convex_Icc _ _))

include b in
lemma full : (interior (region f)).Nonempty := by
  have h : Icc 0 1 ×ˢ Icc 0 (1/4) ⊆ region f :=
    fun _ hx => ⟨hx.1, ⟨hx.2.1, hx.2.2.trans (by norm_num)⟩,
      hx.2.2.trans (b _ hx.1).1.le⟩
  refine ⟨(fun _ => 1/2, 1/8), interior_mono h ?_⟩
  rw [interior_prod_eq, ← pi_univ_Icc, interior_pi_set finite_univ]
  norm_num [interior_Icc, mem_pi]

include ha b in
lemma volume_region :
    volume (region f) = ENNReal.ofReal (∫ t in Icc 0 1, f t) := by
  change (volume.prod volume) (region f) = _
  have pos : 0 ≤ᵐ[volume.restrict (Icc 0 1)] f :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
      (show (0:ℝ) ≤ 1/4 by norm_num).trans (b _ ht).1.le
  rw [Measure.prod_apply (compact ha).measurableSet,
    ofReal_integral_eq_lintegral_ofReal (ha.continuousOn.integrableOn_compact isCompact_Icc) pos,
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Icc 0 1
  · have e : Prod.mk t ⁻¹' region f = Icc 0 (f t) :=
      ext fun _ => ⟨fun h => ⟨h.2.1.1, h.2.2⟩, fun h =>
        ⟨ht, ⟨h.1, h.2.trans ((b _ ht).2.1.le.trans (by norm_num))⟩, h.2⟩⟩
    rw [e, Real.volume_Icc, sub_zero, indicator_of_mem ht]
  · have e : Prod.mk t ⁻¹' region f = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => ht h.1
    rw [e, measure_empty, indicator_of_notMem ht]

end Slice

abbrev CVec (n : ℕ) := Fin n → ℂ

abbrev Heights (p k d : ℕ) := CVec p × CVec k × CVec d → ℂ

def emb (x : Vec p × Vec k × Vec d) : CVec p × CVec k × CVec d :=
  (cplx x.1, cplx x.2.1, cplx x.2.2)

lemma analyticAt_emb {x : Vec p × Vec k × Vec d} : AnalyticAt ℝ emb x :=
  (analyticAt_cplx.comp analyticAt_fst).prod
    ((analyticAt_cplx.comp (analyticAt_fst.comp analyticAt_snd)).prod
      (analyticAt_cplx.comp (analyticAt_snd.comp analyticAt_snd)))

/-- Real height function certified by a complex function. -/
def height (H : Heights p k d) (x : Vec p × Vec k × Vec d) : ℝ :=
  (H (emb x)).re

/-- Domain certified. -/
def domain (H : Heights p k d) : Set (Vec p × Vec k × Vec d) :=
  {x | AnalyticAt ℂ H (emb x)}

lemma domain_open (H : Heights p k d) : IsOpen (domain H) :=
  (isOpen_analyticAt ℂ H).preimage
    (continuous_iff_continuousAt.mpr fun _ => analyticAt_emb.continuousAt)

lemma height_analytic (H : Heights p k d) :
    AnalyticOnNhd ℝ (height H) (domain H) := by
  rintro x (hx : AnalyticAt ℂ H _)
  exact (Complex.reCLM.analyticAt _).comp (hx.restrictScalars.comp analyticAt_emb)

/-- Field-checkable conditions on a candidate. -/
def Guard (H : Heights p k d) : Prop :=
  ∀ a u, u ∈ witnesses k →
    (∀ t ∈ Icc 0 1, (a,u,t) ∈ domain H) ∧ TestBounds (fun t => height H (a,u,t))

lemma Guard.analytic {H : Heights p k d} (g : Guard H) (a : Vec p) {u : Vec k}
    (hu : u ∈ witnesses k) :
    AnalyticOnNhd ℝ (fun t => height H (a,u,t)) (Icc 0 1) :=
  (height_analytic H).comp
    (fun _ _ => analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    (fun _ => (g a u hu).1 _)

lemma Guard.good {φ : Fml VLang p} {H : Heights p k d} (g : Guard H)
    (v : VolumeSpec φ (height H)) :
    GoodHeight φ (domain H) (height H) := by
  refine ⟨domain_open _, height_analytic _, fun _ h => (g _ _ h.2.1).1 _ h.2.2, ?_, v.2⟩
  intro a u hu
  have h := g.analytic a hu
  have b := (g a u hu).2
  exact ⟨regular h, bounds_of_test h b, compact h, convex h b, full b, v.1 a u hu⟩

/-- Non-effective seam: existence of certified heights. -/
def AllHeights : Prop :=
  ∀ p (φ : Fml VLang p), ∃ (k d : ℕ) (H : Heights p k d),
    1 ≤ k ∧ 1 ≤ d ∧ Geo.SA ∅ H ∧ Guard H ∧ VolumeSpec φ (height H)

end OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest
