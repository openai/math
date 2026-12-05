module

public import OAI.Yamabe.Fredholm.VolumeForm
public import OAI.Yamabe.Manifolds.Orientation.Standard
public import OAI.Yamabe.TorusCap.Hexagonal.Frame
import OAI.Yamabe.Manifolds.Alternating.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.Tube.CollarOrientation
public import OAI.Yamabe.Manifolds.Tube.Gluing
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.TorusOrientation
import OAI.Yamabe.Manifolds.Orientation.Stokes
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Manifolds.Orientation.MetricIntegral
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Manifolds.LaplacianVolumeForm
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.LaplacianMusical
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.Solder.Volume
import OAI.Yamabe.TorusCap.Hexagonal.Identities
import OAI.Yamabe.TorusCap.Hexagonal.HexagonalIntegral

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

open scoped Yamabe.NormedInstances
open Manifolds TorusCap

open Fredholm

-- If A is a Euclidean-space top form normalized on the standard
-- basis, insert v and evaluate on the remaining coordinate vectors
-- to read off the normal component.
private theorem rn_insert {n : ℕ} (A : Alternating (Rn (n+1)) ℝ (n+1))
    (ha : A (Rn.basis (n+1)) = 1) (v : Rn (n+1)) :
    Alternating.contract v A (fun i => Rn.basis (n+1) i.succ) = v 0 := by
  conv_lhs => rw [← Rn.sum_smul_basis v]
  rw [Alternating.contract_sum_left, ContinuousAlternatingMap.sum_apply, Fin.sum_univ_succ]
  simp only [Alternating.contract_smul_left, ContinuousAlternatingMap.smul_apply, Alternating.contract_apply]
  rw [Finset.sum_eq_zero, add_zero]
  · change _ • A (Fin.cons _ (Fin.tail (Rn.basis (n+1)))) = _
    rw [Fin.cons_self_tail, ha, smul_eq_mul, mul_one]
  · intro i _
    rw [A.map_eq_zero_of_eq _ (i := i.succ) (j := 0), smul_zero]
    · simp only [Fin.cons_succ, Fin.cons_zero]
    · exact Fin.succ_ne_zero i

public theorem insert_at_hex {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : ℝ × (Fin 3 → ℝ) →L[ℝ] E}
    {q : LinearOrientation (ℝ × (Fin 3 → ℝ))} {o : LinearOrientation E} {g : Gram E}
    (hU : q.Pos o U) (hF : q.Pos (LinearOrientation.coordinateOrientation 4) Hexagonal.frameL)
    (hg : g.pull U = (Gram.std E4).pull Hexagonal.frameL)
    (hr : (Gram.std E4).volForm (LinearOrientation.coordinateOrientation 4) 4 E4.basis = 1)
    (v : E) :
    Alternating.contract v (g.volForm o 4) (fun i => U (0, Hexagonal.e i)) = g v (U (1, 0)) := by
  obtain ⟨w, rfl⟩ := hU.1.2 v
  have hd : Module.finrank ℝ (ℝ × (Fin 3 → ℝ)) = 4 := by
    simp [Module.finrank_prod]
  change Alternating.pull U (Alternating.contract (U w) (g.volForm o 4)) (fun i => (0, Hexagonal.e i)) =
    g.pull U w (1, 0)
  rw [← Alternating.contract_pull, ← Gram.volForm_pull g hd hU, hg,
      Gram.volForm_pull _ hd hF, Alternating.contract_pull, Alternating.pull_apply]
  simp only [ContinuousLinearEquiv.coe_coe, ← Hexagonal.col_succ, Hexagonal.frameL_col]
  rw [rn_insert _ hr]
  change _ = inner ℝ (Hexagonal.frameL w) (Hexagonal.frameL (1, 0))
  rw [← Hexagonal.col_zero, Hexagonal.frameL_col, Rn.inner_basis]

end Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

end OAI

namespace OAI

/-!
# Divergence theorem for a Hexagonal boundary torus
-/

set_option autoImplicit false

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

open Manifolds TorusCap
open MeasureTheory Set

venues X E
variable [CompactSpace X]
variable {t : Tube X Tor3} {o : Orientation X} {g : Riemannian X}
variable (ho : o.Regular) (ht : t.Regular) (hc : t.Covers) (hp : t.Oriented o threeTorusOrientation)
  (hg : g.SmoothMetric ⊤) (hh : EqOn (Riemannian.pullWithin t t.domain g) (Solder.metric Hexagonal.frame) t.domain)
include ho ht hc hp hg hh

public theorem integral_divg {V : X → E} (hv : (tangentBundle X).SmoothSection 1 V) :
    (∫ x, divergence g V x ∂g.volumeMeasure) =
      t.side.boundarySign * ∫ y, g (t.centralSlice y) (V (t.centralSlice y)) (diffWithin t t.domain (0, y) (1, 0)) := by
  have hd : Module.finrank ℝ E = 4 := by
    rw [← (LinearEquiv.ofBijective _ (hp _ (t.centralSlice_domain 0)).1).finrank_eq]
    simp [Module.finrank_prod]
  let α : Form X ℝ 3 := fun x => Alternating.contract (V x) (g.volumeForm o 4 x)
  have hg1 : g.SmoothMetric 1 := hg.of_le le_top
  have hg0 : g.SmoothMetricOn 0 univ := fun x _ => hg.of_le le_top x
  have ha : ((1 : VectorBundle X ℝ).forms 3).SmoothSection 1 α := by
    have hvol := Riemannian.SmoothSection_volumeForm hd ho hg1
    exact fun x => Bundle.SmoothSectionWithin.alternatingTensors_contract (hv x) (hvol x)
  have hda : exteriorDerivative α = fun x => divergence g V x • g.volumeForm o 4 x :=
    funext fun x => exteriorDerivative_contract_volForm hd (hg1 x) (ho x (mem_univ _)) (hv x)
  have hst := t.stokes hd (by simp) ho ht hc hp ha
    (HasCompactSupport.of_compactSpace _)
  rw [hda, Orientation.integralForm_smul_volForm _ hd hg0 MeasurableSet.univ, setIntegral_univ,
    orientTor3_intF, smul_eq_mul] at hst
  rw [hst]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have hmid : (fun i => diff t.centralSlice y (Hexagonal.e i)) =
      fun i => diffWithin t t.domain (0,y) (0, Hexagonal.e i) := by
    rw [ht.diff_centralSlice]
    rfl
  change α (t.centralSlice y) (fun i => diff t.centralSlice y (Hexagonal.e i)) = _
  rw [hmid]
  exact insert_at_hex (hp _ (t.centralSlice_domain y))
    (Hexagonal.geometry.frame_pos (0,y)) (hh (t.centralSlice_domain y)) (Gram.volForm_rn_basis 4) (V (t.centralSlice y))

public theorem integral_codiv {α : X → E →L[ℝ] ℝ}
    (ha : ((tangentBundle X).hom (1 : VectorBundle X ℝ)).SmoothSection 1 α) :
    (∫ x, covariantDivergence g α x ∂g.volumeMeasure) =
      t.side.boundarySign * ∫ y, α (t.centralSlice y) (diffWithin t t.domain (0, y) (1, 0)) := by
  let V := fun x => (g x).inverse (α x)
  have hv : (tangentBundle X).SmoothSection 1 V :=
    fun x => (Bundle.SmoothFiberMetricWithin.sharp (hg.of_le le_top x)).clm_apply (ha x)
  have he : covariantDivergence g α = divergence g V :=
    funext fun x => (divergenceWithin_sharp uniqueDiffOnLeaves_univ (mem_univ x) (hg.of_le le_top x) (ha x)).symm
  rw [he, integral_divg ho ht hc hp hg hh hv]
  simp only [V, fun x => (hg.isGram x).apply_inverse]

public theorem integral_lap {f : X → ℝ} (hf : Smooth 2 f) :
    (∫ x, laplacian g f x ∂g.volumeMeasure) =
      t.side.boundarySign * ∫ y, diffWithin (f ∘ t) t.domain (0, y) (1, 0) := by
  have he : laplacian g f = covariantDivergence g (diff f) := laplacianWithin_eq_covariantDivergenceWithin
  have hd : ((tangentBundle X).hom (1 : VectorBundle X ℝ)).SmoothSection 1 (diff f) :=
    fun x => SmoothWithin.smoothSectionWithin_dual_diffWithin (hf x) uniqueDiffOnLeaves_univ (mem_univ _)
  rw [he, integral_codiv ho ht hc hp hg hh hd]
  have hu : UniqueDiffOnLeaves t.domain := t.uniqueDiffOnLeaves_domain
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp only
  rw [diffWithin_comp_smoothAt (t.centralSlice_domain y) hu ((hf _).of_le (by decide)) ((ht.smoothOn _ (t.centralSlice_domain y)).of_le le_top)]
  rfl

end Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

end OAI

namespace OAI

/-!
# Divergence theorem for a Hexagonal boundary torus
-/

set_option autoImplicit false

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Localization.Seam.ChernWeil

open Manifolds TorusCap
open MeasureTheory Set

venues X E
variable [CompactSpace X]
variable {t : Tube X Tor3} {o : Orientation X} {g : Riemannian X}
variable (ho : o.Regular) (ht : t.Regular) (hc : t.Covers) (hp : t.Oriented o threeTorusOrientation)
  (hg : g.SmoothMetric ⊤) (hh : EqOn (Riemannian.pullWithin t t.domain g) (Solder.metric Hexagonal.frame) t.domain)
include ho ht hc hp hg hh

public theorem integral_divg {V : X → E} (hv : (tangentBundle X).SmoothSection 1 V) :
    (∫ x, divergence g V x ∂g.volumeMeasure) =
      t.side.boundarySign * ∫ y, g (t.centralSlice y) (V (t.centralSlice y)) (diffWithin t t.domain (0, y) (1, 0)) :=
  (ChargeEstimates.integral_divg ho ht hc hp hg hh hv)

public theorem integral_codiv {α : X → E →L[ℝ] ℝ}
    (ha : ((tangentBundle X).hom (1 : VectorBundle X ℝ)).SmoothSection 1 α) :
    (∫ x, covariantDivergence g α x ∂g.volumeMeasure) =
      t.side.boundarySign * ∫ y, α (t.centralSlice y) (diffWithin t t.domain (0, y) (1, 0)) :=
  (ChargeEstimates.integral_codiv ho ht hc hp hg hh ha)

public theorem integral_lap {f : X → ℝ} (hf : Smooth 2 f) :
    (∫ x, laplacian g f x ∂g.volumeMeasure) =
      t.side.boundarySign * ∫ y, diffWithin (f ∘ t) t.domain (0, y) (1, 0) :=
  (ChargeEstimates.integral_lap ho ht hc hp hg hh hf)

end Yamabe.Localization.Seam.ChernWeil

end OAI
