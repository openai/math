module

public import OAI.Yamabe.Clutching.Charge
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.Solder.Forms
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Monopole.DualityComponentsDefs
public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Monopole.GaugeSDNode
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.Solder.Integral
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.Manifolds.Solder.Frame
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Manifolds.DensityCompactSet
import OAI.Yamabe.Monopole.DualityComponents
import OAI.Yamabe.Monopole.AdjointDuality

namespace OAI

/-!
Charge via self-dual and anti-self-dual splitting. Evaluate the characteristic form on
the solder frame, where it is a difference of squared norms.
After verifying regularity of these scalar functions, we integrate
to get the Chern–Weil energy formula.
-/

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Clutching

open Manifolds Monopole Set
open scoped Yamabe.NormedInstances

open MeasureTheory

section

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set X} {x : X} {B : Bundle X AdjointGaugeGroup} {A : Connection X AdjointGaugeGroup}
  {P : Bundle X SO4} {θ : Solder X E4}

/-- Pointwise Chern–Weil density in solder. -/
theorem topScalar_chernWeilWithin (θ : Solder X E4) (B : Bundle X AdjointGaugeGroup)
    (A : Connection X AdjointGaugeGroup) (s) (i) (x) :
    θ.topScalar (chernWeilWithin B A s i) x =
      ‖DualityComponents.node i (θ.sd (B.curvatureWithin A s) x)‖ ^ 2 -
      ‖DualityComponents.node i (θ.asd (B.curvatureWithin A s) x)‖ ^ 2 := by
  let F : Alternating E GaugeAlgebra 2 := B.curvatureWithin A s x
  have h (j k : Fin 4) :
      Alternating.map (GaugeAlgebra.node i) (Alternating.pull (θ x).inverse F) ![E4.basis j, E4.basis k] =
      GaugeAlgebra.node i (F ![θ.frame x j, θ.frame x k]) := by
    rw [Alternating.map_apply, Alternating.pull_apply]
    congr 2
    funext z
    fin_cases z <;> rfl
  have q := DualityComponents.plus_sq_sub_minus_sq (Alternating.map (GaugeAlgebra.node i) (Alternating.pull (θ x).inverse F))
  simp only [DualityComponents.plus_map, DualityComponents.minus_map, h] at q
  rw [Solder.topScalar, chernWeilWithin_eval]
  exact q.symm

variable [FiniteDimensional ℝ E] [RegularModel X ⊤] {n : ℕ∞}

/-! ## Regularity -/

private theorem smoothWithin_node_norm {Q : VectorBundle X (DualityComponents GaugeAlgebra)}
    {v : X → DualityComponents GaugeAlgebra} (i : Node)
    (hv : Q.SmoothSectionWithin n v s x)
    (hn : ∀ y z, ‖DualityComponents.node i (Q.frame x y z)‖ = ‖DualityComponents.node i z‖) :
    SmoothWithin n (fun y => ‖DualityComponents.node i (v y)‖ ^ 2) s x := by
  let L : DualityComponents GaugeAlgebra →L[ℝ] DualityComponents GaugeAlgebra →L[ℝ] ℝ := innerSL ℝ
  have ha := SmoothWithin.clm hv (DualityComponents.node i)
  have hs := (ha.clm L).clm_apply ha
  exact hs.congr_of_insert (fun y _ => by
    change _ = inner ℝ (_ : DualityComponents GaugeAlgebra) _
    rw [real_inner_self_eq_norm_sq,
      ← hn y ((Q.frame x y).symm _), ContinuousLinearEquiv.apply_symm_apply])

private theorem smoothWithin_total_norm {v : X → DualityComponents GaugeAlgebra}
    (hv : ∀ i, SmoothWithin n (fun y => ‖DualityComponents.node i (v y)‖ ^ 2) s x) :
    SmoothWithin n (fun y => ‖v y‖ ^ 2) s x := by
  have hs : SmoothWithin n (fun y => ∑ i, ‖DualityComponents.node i (v y)‖ ^ 2) s x :=
    SmoothWithin.sum fun i _ => hv i
  simpa only [DualityComponents.sum_norm_node_sq] using hs

theorem smoothWithin_norm_node_sd_curvW_sq (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (_hP : P.RegularWithin ⊤ s x) (hθ : P.SmoothSolderWithin n θ s x)
    (hB : B.RegularWithin ⊤ s x) (hA : B.SmoothConnectionWithin (n+1) A s x) (i) :
    SmoothWithin n (fun y => ‖DualityComponents.node i (θ.sd (B.curvatureWithin A s) y)‖ ^ 2) s x := by
  have hv := (DualityComponents.vw_plusVia (P := P) (Q := B.ad) hθ.1 hθ.isInvertible).clm_apply
     (hA.curvatureWithin n hx hs (hB.of_le le_top))
  apply smoothWithin_node_norm i hv
  intro y z
  exact DualityComponents.norm_node_rotMap_ad (P.frame x y) (B.frame x y) i z

theorem smooth_norm_node_sd_curv_sq
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder n θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection (n+1) A) (i) :
    Smooth n (fun x => ‖DualityComponents.node i (θ.sd (B.curvature A) x)‖ ^ 2) :=
  fun x => smoothWithin_norm_node_sd_curvW_sq (mem_univ x) uniqueDiffOnLeaves_univ (hP x) (hθ x) (hB x) (hA x) i

theorem smoothWithin_norm_node_asd_curvW_sq (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (_hP : P.RegularWithin ⊤ s x) (hθ : P.SmoothSolderWithin n θ s x)
    (hB : B.RegularWithin ⊤ s x) (hA : B.SmoothConnectionWithin (n+1) A s x) (i) :
    SmoothWithin n (fun y => ‖DualityComponents.node i (θ.asd (B.curvatureWithin A s) y)‖ ^ 2) s x := by
  have hv := (DualityComponents.vw_minusVia (P := P) (Q := B.ad) hθ.1 hθ.isInvertible).clm_apply
     (hA.curvatureWithin n hx hs (hB.of_le le_top))
  apply smoothWithin_node_norm i hv
  intro y z
  exact DualityComponents.norm_node_rotMapAnti_ad (P.frame x y) (B.frame x y) i z

theorem smooth_norm_node_asd_curv_sq
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder n θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection (n+1) A) (i) :
    Smooth n (fun x => ‖DualityComponents.node i (θ.asd (B.curvature A) x)‖ ^ 2) :=
  fun x => smoothWithin_norm_node_asd_curvW_sq (mem_univ x) uniqueDiffOnLeaves_univ (hP x) (hθ x) (hB x) (hA x) i

theorem smoothWithin_norm_sd_curvW_sq (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin ⊤ s x) (hθ : P.SmoothSolderWithin n θ s x)
    (hB : B.RegularWithin ⊤ s x) (hA : B.SmoothConnectionWithin (n+1) A s x) :
    SmoothWithin n (fun y => ‖θ.sd (B.curvatureWithin A s) y‖ ^ 2) s x :=
  smoothWithin_total_norm (smoothWithin_norm_node_sd_curvW_sq hx hs hP hθ hB hA)

theorem smooth_norm_sd_curv_sq
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder n θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection (n+1) A) :
    Smooth n (fun x => ‖θ.sd (B.curvature A) x‖ ^ 2) :=
  fun x => smoothWithin_norm_sd_curvW_sq (mem_univ x) uniqueDiffOnLeaves_univ (hP x) (hθ x) (hB x) (hA x)

theorem smoothWithin_norm_asd_curvW_sq (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin ⊤ s x) (hθ : P.SmoothSolderWithin n θ s x)
    (hB : B.RegularWithin ⊤ s x) (hA : B.SmoothConnectionWithin (n+1) A s x) :
    SmoothWithin n (fun y => ‖θ.asd (B.curvatureWithin A s) y‖ ^ 2) s x :=
  smoothWithin_total_norm (smoothWithin_norm_node_asd_curvW_sq hx hs hP hθ hB hA)

theorem smooth_norm_asd_curv_sq
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder n θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection (n+1) A) :
    Smooth n (fun x => ‖θ.asd (B.curvature A) x‖ ^ 2) :=
  fun x => smoothWithin_norm_asd_curvW_sq (mem_univ x) uniqueDiffOnLeaves_univ (hP x) (hθ x) (hB x) (hA x)

end

/-! ## Integrability -/

venues X E

variable {s : Set X} {B : Bundle X AdjointGaugeGroup} {A : Connection X AdjointGaugeGroup}
  {P : Bundle X SO4} {θ : Solder X E4}

private theorem int_aux
    (_hP : P.RegularOn ⊤ s) (hθ : P.SmoothSolderOn ⊤ θ s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s)
    {f : X → ℝ} (hf : SmoothOn 0 f s) :
    IntegrableOn f K θ.metric.volumeMeasure :=
  have hm : θ.metric.SmoothMetricOn ⊤ K := fun x hx => (hθ.mono hKs x hx).metric
  integrableOn_of_continuousOn_compact (hf.continuousOn.mono hKs) hK
    (hm.volumeMeasure_lt_top hK).ne

theorem integrableOn_norm_node_sd_curvW_sq (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularOn ⊤ s) (hθ : P.SmoothSolderOn ⊤ θ s)
    (hB : B.RegularOn ⊤ s) (hA : B.SmoothConnectionOn 1 A s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) (i) :
    IntegrableOn (fun x => ‖DualityComponents.node i (θ.sd (B.curvatureWithin A s) x)‖ ^ 2) K θ.metric.volumeMeasure :=
  int_aux hP hθ hK hKs fun x hx =>
    smoothWithin_norm_node_sd_curvW_sq hx hs (hP x hx) ((hθ x hx).of_le le_top)
      (hB x hx) (hA x hx) i

theorem integrable_norm_node_sd_curv_sq [CompactSpace X]
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 1 A) (i) :
    Integrable (fun x => ‖DualityComponents.node i (θ.sd (B.curvature A) x)‖ ^ 2) θ.metric.volumeMeasure :=
  integrableOn_univ.mp <| integrableOn_norm_node_sd_curvW_sq uniqueDiffOnLeaves_univ
    (P := P) (fun x _ => hP x) (fun x _ => hθ x)
    (fun x _ => hB x) (fun x _ => hA x) isCompact_univ (Subset.refl _) i

theorem integrableOn_norm_node_asd_curvW_sq (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularOn ⊤ s) (hθ : P.SmoothSolderOn ⊤ θ s)
    (hB : B.RegularOn ⊤ s) (hA : B.SmoothConnectionOn 1 A s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) (i) :
    IntegrableOn (fun x => ‖DualityComponents.node i (θ.asd (B.curvatureWithin A s) x)‖ ^ 2) K θ.metric.volumeMeasure :=
  int_aux hP hθ hK hKs fun x hx =>
    smoothWithin_norm_node_asd_curvW_sq hx hs (hP x hx) ((hθ x hx).of_le le_top)
      (hB x hx) (hA x hx) i

theorem integrable_norm_node_asd_curv_sq [CompactSpace X]
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 1 A) (i) :
    Integrable (fun x => ‖DualityComponents.node i (θ.asd (B.curvature A) x)‖ ^ 2) θ.metric.volumeMeasure :=
  integrableOn_univ.mp <| integrableOn_norm_node_asd_curvW_sq uniqueDiffOnLeaves_univ
    (P := P) (fun x _ => hP x) (fun x _ => hθ x)
    (fun x _ => hB x) (fun x _ => hA x) isCompact_univ (Subset.refl _) i

theorem integrableOn_norm_sd_curvW_sq (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularOn ⊤ s) (hθ : P.SmoothSolderOn ⊤ θ s)
    (hB : B.RegularOn ⊤ s) (hA : B.SmoothConnectionOn 1 A s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) :
    IntegrableOn (fun x => ‖θ.sd (B.curvatureWithin A s) x‖ ^ 2) K θ.metric.volumeMeasure :=
  int_aux hP hθ hK hKs fun x hx =>
    smoothWithin_norm_sd_curvW_sq hx hs (hP x hx) ((hθ x hx).of_le le_top)
      (hB x hx) (hA x hx)

theorem integrable_norm_sd_curv_sq [CompactSpace X]
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 1 A) :
    Integrable (fun x => ‖θ.sd (B.curvature A) x‖ ^ 2) θ.metric.volumeMeasure :=
  integrableOn_univ.mp <| integrableOn_norm_sd_curvW_sq uniqueDiffOnLeaves_univ
    (P := P) (fun x _ => hP x) (fun x _ => hθ x)
    (fun x _ => hB x) (fun x _ => hA x) isCompact_univ (Subset.refl _)

theorem integrableOn_norm_asd_curvW_sq (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularOn ⊤ s) (hθ : P.SmoothSolderOn ⊤ θ s)
    (hB : B.RegularOn ⊤ s) (hA : B.SmoothConnectionOn 1 A s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) :
    IntegrableOn (fun x => ‖θ.asd (B.curvatureWithin A s) x‖ ^ 2) K θ.metric.volumeMeasure :=
  int_aux hP hθ hK hKs fun x hx =>
    smoothWithin_norm_asd_curvW_sq hx hs (hP x hx) ((hθ x hx).of_le le_top)
      (hB x hx) (hA x hx)

theorem integrable_norm_asd_curv_sq [CompactSpace X]
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 1 A) :
    Integrable (fun x => ‖θ.asd (B.curvature A) x‖ ^ 2) θ.metric.volumeMeasure :=
  integrableOn_univ.mp <| integrableOn_norm_asd_curvW_sq uniqueDiffOnLeaves_univ
    (P := P) (fun x _ => hP x) (fun x _ => hθ x)
    (fun x _ => hB x) (fun x _ => hA x) isCompact_univ (Subset.refl _)

/-! ## Energy formula -/

theorem intF_chernWeilWithin (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularOn ⊤ s) (hθ : P.SmoothSolderOn ⊤ θ s)
    (hB : B.RegularOn ⊤ s) (hA : B.SmoothConnectionOn 1 A s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) (i) :
    θ.orient.integralForm K (chernWeilWithin B A s i) =
      (∫ x in K, ‖DualityComponents.node i (θ.sd (B.curvatureWithin A s) x)‖ ^ 2 ∂θ.metric.volumeMeasure) -
      (∫ x in K, ‖DualityComponents.node i (θ.asd (B.curvatureWithin A s) x)‖ ^ 2 ∂θ.metric.volumeMeasure) := by
  rw [← (hθ.mono hKs).integral_topScalar hK.measurableSet (chernWeilWithin B A s i)]
  simp only [topScalar_chernWeilWithin]
  exact integral_sub
    (integrableOn_norm_node_sd_curvW_sq hs hP hθ hB hA hK hKs i)
    (integrableOn_norm_node_asd_curvW_sq hs hP hθ hB hA hK hKs i)

omit [TopologicalSpace X] [Space X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace
    X] [BorelSpace X] [Unparameterized X] in
private theorem sum_node_int (v : X → DualityComponents GaugeAlgebra) (μ : Measure X)
    (hv : ∀ i, Integrable (fun x => ‖DualityComponents.node i (v x)‖^2) μ) :
    ∑ i, (∫ x, ‖DualityComponents.node i (v x)‖^2 ∂μ) = ∫ x, ‖v x‖^2 ∂μ := by
  rw [← integral_finsetSum _ (fun i _ => hv i)]
  simp only [DualityComponents.sum_norm_node_sq]

theorem sum_intF_chernWeilWithin (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularOn ⊤ s) (hθ : P.SmoothSolderOn ⊤ θ s)
    (hB : B.RegularOn ⊤ s) (hA : B.SmoothConnectionOn 1 A s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) :
    ∑ i, θ.orient.integralForm K (chernWeilWithin B A s i) =
      (∫ x in K, ‖θ.sd (B.curvatureWithin A s) x‖ ^ 2 ∂θ.metric.volumeMeasure) -
      (∫ x in K, ‖θ.asd (B.curvatureWithin A s) x‖ ^ 2 ∂θ.metric.volumeMeasure) := by
  simp only [intF_chernWeilWithin hs hP hθ hB hA hK hKs, Finset.sum_sub_distrib]
  rw [sum_node_int _ _ (integrableOn_norm_node_sd_curvW_sq hs hP hθ hB hA hK hKs),
    sum_node_int _ _ (integrableOn_norm_node_asd_curvW_sq hs hP hθ hB hA hK hKs)]

variable [CompactSpace X]

theorem intF_chernWeil
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 1 A) (i) :
    θ.orient.integralForm univ (chernWeil B A i) =
      (∫ x, ‖DualityComponents.node i (θ.sd (B.curvature A) x)‖ ^ 2 ∂θ.metric.volumeMeasure) -
      (∫ x, ‖DualityComponents.node i (θ.asd (B.curvature A) x)‖ ^ 2 ∂θ.metric.volumeMeasure) := by
  simpa only [setIntegral_univ] using intF_chernWeilWithin uniqueDiffOnLeaves_univ
    (P := P) (θ := θ) (B := B) (A := A)
    (fun x _ => hP x) (fun x _ => hθ x)
    (fun x _ => hB x) (fun x _ => hA x) isCompact_univ (Subset.refl _) i

theorem sum_intF_chernWeil
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 1 A) :
    ∑ i, θ.orient.integralForm univ (chernWeil B A i) =
      (∫ x, ‖θ.sd (B.curvature A) x‖ ^ 2 ∂θ.metric.volumeMeasure) -
      (∫ x, ‖θ.asd (B.curvature A) x‖ ^ 2 ∂θ.metric.volumeMeasure) := by
  simpa only [setIntegral_univ] using sum_intF_chernWeilWithin uniqueDiffOnLeaves_univ
    (P := P) (θ := θ) (B := B) (A := A)
    (fun x _ => hP x) (fun x _ => hθ x)
    (fun x _ => hB x) (fun x _ => hA x) isCompact_univ (Subset.refl _)

variable [Boundaryless X]

private theorem charge_formula_solder
    (_hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 2 A) (i) :
    (-8 * Real.pi^2) * charge θ.orient B i = θ.orient.integralForm univ (chernWeil B A i) := by
  cases isEmpty_or_nonempty X
  · have he : chernWeil B B.defaultConn i = chernWeil B A i := funext isEmptyElim
    rw [charge, he, mul_div_cancel₀ _ (by simp [Real.pi_ne_zero])]
  · obtain ⟨x⟩ := ‹Nonempty X›
    have hd : Module.finrank ℝ E = 4 := θ.finrank (hθ x).isInvertible
    exact charge_formula hd (hθ.orient) hB hA i

theorem mul_charge_energy
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 2 A) (i) :
    (-8 * Real.pi^2) * charge θ.orient B i =
      (∫ x, ‖DualityComponents.node i (θ.sd (B.curvature A) x)‖ ^ 2 ∂θ.metric.volumeMeasure) -
      (∫ x, ‖DualityComponents.node i (θ.asd (B.curvature A) x)‖ ^ 2 ∂θ.metric.volumeMeasure) :=
  (charge_formula_solder hP hθ hB hA i).trans
    (intF_chernWeil hP hθ hB (hA.of_le one_le_two) i)

theorem mul_sum_charge_energy
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 2 A) :
    (-8 * Real.pi^2) * (∑ i, charge θ.orient B i) =
      (∫ x, ‖θ.sd (B.curvature A) x‖ ^ 2 ∂θ.metric.volumeMeasure) -
      (∫ x, ‖θ.asd (B.curvature A) x‖ ^ 2 ∂θ.metric.volumeMeasure) := by
  rw [Finset.mul_sum]
  simp only [charge_formula_solder hP hθ hB hA]
  exact sum_intF_chernWeil hP hθ hB (hA.of_le one_le_two)

theorem charge_nonneg_of_Fplus_zero
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 2 A)
    {i} (h : ∀ x, DualityComponents.node i (θ.sd (B.curvature A) x) = 0) :
    0 ≤ charge θ.orient B i := by
  by_contra! hn
  have hp : -8 * Real.pi^2 < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (pow_pos Real.pi_pos _)
  have hc := mul_pos_of_neg_of_neg hp hn
  apply not_le_of_gt hc
  rw [mul_charge_energy hP hθ hB hA i]
  simp only [h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, sub_nonpos]
  exact integral_nonneg fun x => sq_nonneg _

end Yamabe.Clutching

end
end
end OAI
