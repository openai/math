module

public import OAI.Yamabe.TorusCap.Boundary.CompactnessFormulaData
import OAI.Yamabe.Monopole.EquationAlgebra
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.Gram.Trace
import OAI.Yamabe.Manifolds.Alternating.Wedge
import Mathlib.Analysis.Calculus.FDeriv.Equiv

namespace OAI

/-! # The cylinder formula -/

noncomputable section
namespace Yamabe.TorusCap.Boundary.Compactness.FourierAnalysis

open Manifolds Monopole Collar
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

/-! ## Flat computation of the first-order curvature term -/

section
variable {X E V : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exterior derivative of a one-form when the tangent bundle is
literally trivial in chart frames. -/
theorem drW_of1_flat (ht : tangentBundle X = 1) (A : X → E →L[ℝ] V) {s : Set X}
    {x : X} (hx : UniqueDiffWithinLeaf s x) (v w : E) :
    exteriorDerivativeWithin (fun y => Alternating.of1 (A y)) s x ![v, w] =
      diffWithin A s x v w - diffWithin A s x w v := by
  rw [exteriorDerivativeWithin, ht]
  let L : (E →L[ℝ] V) ≃L[ℝ] Alternating E V 1 := Alternating.equiv1.toContinuousLinearEquiv
  have h : diffWithin (fun y => Alternating.of1 (A y)) s x =
      L.toContinuousLinearMap ∘L diffWithin A s x :=
    L.comp_fderivWithin (f := A ∘ inverseCoord x) hx
  change ContinuousAlternatingMap.alternatizeUncurryFin
    (diffWithin (fun y => Alternating.of1 (A y)) s x) ![v, w] = _
  rw [h, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]
  rfl

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Tan4" => ℝ × (Fin 3 → ℝ)

/-- Basis columns in the Hexagonal frame. -/
theorem col_hex (x : ℝ × Tor3) (i : Fin 4) :
    (Hexagonal.frame x).inverse (E4.basis i) = Hexagonal.col i := by
  rw [Hexagonal.frame_inverse]
  change Hexagonal.frameL.symm _ = _
  rw [← Hexagonal.frameL_col, Hexagonal.frameL.symm_apply_apply]

/-- Expand the cyclic index formula in the physical frame. -/
theorem plus_symbol (D : Fin 4 → Fin 4 → V) (ω : Alternating E4 V 2)
    (hω : ∀ i j, ω ![E4.basis i, E4.basis j] = D i j - D j i)
    (j : Fin 3) :
    DualityComponents.plus ω j = D 0 j.succ + ∑ i : Fin 3,
      ((if j = i + 2 then D i.succ (i + 1).succ else 0) -
        (if j = i + 1 then D i.succ (i + 2).succ else 0) -
        (if j = i then D i.succ 0 else 0)) := by
  rw [DualityComponents.plus_apply]
  fin_cases j <;> simp [hω, Fin.sum_univ_three] <;> abel

/-- First-order curvature term in the Hexagonal frame. -/
theorem plus_dr_hex (ht : tangentBundle (ℝ × Tor3) = 1)
    (A : ℝ × Tor3 → (Tan4) →L[ℝ] V) {s : Set (ℝ × Tor3)} {x : ℝ × Tor3}
    (hx : UniqueDiffWithinLeaf s x) (j : Fin 3) :
    let D i j := diffWithin A s x (Hexagonal.col i) (Hexagonal.col j)
    DualityComponents.plusVia (Hexagonal.frame x) (exteriorDerivativeWithin (fun y => Alternating.of1 (A y)) s x) j =
      D 0 j.succ + ∑ i : Fin 3,
        ((if j = i + 2 then D i.succ (i + 1).succ else 0) -
          (if j = i + 1 then D i.succ (i + 2).succ else 0) -
          (if j = i then D i.succ 0 else 0)) := by
  intro D
  rw [DualityComponents.plusVia_apply]
  refine plus_symbol D _ ?_ j
  intro i j
  have he : (Hexagonal.frame x).inverse ∘ ![E4.basis i, E4.basis j] = ![Hexagonal.col i, Hexagonal.col j] := by
    funext k
    fin_cases k <;> simp [col_hex]
  change exteriorDerivativeWithin _ s x ((Hexagonal.frame x).inverse ∘ ![E4.basis i, E4.basis j]) = _
  rw [he]
  exact drW_of1_flat ht A hx _ _

/-! ## The quadratic term -/

open ContinuousLinearMap (compL fst snd inr prodₗᵢ)

local notation "Z" => ConfigurationFiber Cyl
local notation "frame" => Hexagonal.frameL.toContinuousLinearMap

/-- The quadratic curvature and prescription terms. -/
def curvature : Z →L[ℝ] Z →L[ℝ] DualityComponents GaugeAlgebra :=
  let a : Z →L[ℝ] Alternating (TangentFiber Cyl) GaugeAlgebra 1 :=
    Alternating.equiv1.toContinuousLinearEquiv.toContinuousLinearMap ∘L fst ℝ _ _
  (compL ℝ _ _ _ (DualityComponents.plusVia frame) ∘L
    ((2⁻¹ : ℝ) • (Alternating.wedgeL (Lie.ad AdjointGaugeGroup)).bilinearComp a a)) -
  Spinor.momentB.bilinearComp (snd ℝ _ _) (snd ℝ _ _)

/-- Gauge connection correction in the Dirac operator. -/
def dirac : Z →L[ℝ] Z →L[ℝ] Spinor :=
  let action : GaugeAlgebra →L[ℝ] Spinor →L[ℝ] Spinor :=
    SpinGaugeGroup.pos.dLie ∘L inr ℝ _ _
  compL ℝ _ _ _ (Dirac.contract Spinor.cliff frame) ∘L
    (action.precompL (TangentFiber Cyl)).bilinearComp (fst ℝ _ _) (snd ℝ _ _)

/-- The total quadratic term in packed variables. -/
def quadraticTerm : BoundaryFiber →L[ℝ] BoundaryFiber →L[ℝ] TangentialFiber :=
  let both : Z →L[ℝ] Z →L[ℝ] EquationFiber :=
    (prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L curvature.prod dirac
  compL ℝ _ _ _ packOut.toContinuousLinearMap ∘L
    both.bilinearComp pack.symm.toContinuousLinearMap pack.symm.toContinuousLinearMap

theorem Q_apply (z w : Z) :
    quadraticTerm (pack z) (pack w) = packOut (curvature z w, dirac z w) := by
  let u := pack z
  let v := pack w
  change quadraticTerm u v = _
  rw [show z = pack.symm u from (pack.symm_apply_apply _).symm,
    show w = pack.symm v from (pack.symm_apply_apply _).symm]
  rfl

variable {s : Set Cyl} {z : Configuration Cyl} {x : Cyl}

/-- Curvature split into first order and quadratic. -/
theorem split_curvature :
    (cylinderEquation.operatorWithin 1 z s x).1 =
      DualityComponents.plusVia (Hexagonal.frame x) (exteriorDerivativeWithin (fun y => Alternating.of1 (z.A y)) s x) +
      curvature (z x) (z x) := by
  change DualityComponents.plusVia (Hexagonal.frame x) ((1 : Bundle Cyl SpinGaugeGroup).adjointGaugeBundle.curvatureWithin _ _ _) -
    Spinor.moment (z x).2 = _
  rw [Bundle.adjointGaugeBundle_one, Bundle.one_curvatureWithin, map_add, add_sub_assoc]
  rfl

/-- Dirac split into first order and quadratic. -/
theorem split_dirac :
    (cylinderEquation.operatorWithin 1 z s x).2 =
      Dirac.contract Spinor.cliff (Hexagonal.frame x) (diffWithin z.v s x) +
      dirac (z x) (z x) := by
  change cylinderEquation.diracWithin 1 z.A z.v s x = _
  rw [Equation.diracWithin, Dirac.operatorWithin, Bundle.push_one, Bundle.one_covariantDerivativeWithin, map_add]
  rfl

/-! ## The first-order term -/

theorem cntr_sum (a : E4 →L[ℝ] Spinor) :
    Dirac.contractSymbol Spinor.cliff a =
      ∑ i, Spinor.cliff (E4.basis i) (a (E4.basis i)) := by
  rw [Dirac.contractSymbol, ContinuousLinearMap.comp_apply, (IsGramFrame.std E4.basis).trace]
  rfl

theorem diffWithin_pack (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) :
    diffWithin (pack ∘ z) s x = pack.toContinuousLinearMap ∘L diffWithin z s x :=
  pack.comp_fderivWithin (f := z ∘ inverseCoord x) (hs.uniqueDiffWithinLeaf hx)

theorem first_curvature (hs : UniqueDiffOnLeaves s) (hz : SmoothOn 1 z s) (hx : x ∈ s) (i : Fin 3) :
    DualityComponents.plusVia (Hexagonal.frame x) (exteriorDerivativeWithin (fun y => Alternating.of1 (z.A y)) s x) i =
      (firstW (pack ∘ z) s x).connection i := by
  have hd : diffWithin z.A s x = fst ℝ _ _ ∘L diffWithin z s x :=
    diffWithin_fst hx hs (hz x hx)
  rw [plus_dr_hex (tangentBundle_flat Cyl) _ (hs.uniqueDiffWithinLeaf hx), firstW, diffWithin_pack hs hx]
  simp [Hexagonal.col_zero, Hexagonal.col_succ, hd, Finset.sum_apply, TangentialFiber.a_sym, Pi.single_apply]

theorem first_dirac (hs : UniqueDiffOnLeaves s) (hz : SmoothOn 1 z s) (hx : x ∈ s) :
    Dirac.contract Spinor.cliff (Hexagonal.frame x) (diffWithin z.v s x) =
      (firstW (pack ∘ z) s x).spinor := by
  have hd : diffWithin z.v s x = snd ℝ _ _ ∘L diffWithin z s x :=
    diffWithin_snd hx hs (hz x hx)
  rw [Dirac.contract_apply, cntr_sum, Fin.sum_univ_succ, hd, firstW, diffWithin_pack hs hx]
  simp only [ContinuousLinearMap.comp_apply, col_hex, Hexagonal.col_zero, Hexagonal.col_succ, Spinor.cliff_zero]
  simp

/-- Formula for the operator. -/
theorem pack_op (hs : UniqueDiffOnLeaves s) (hz : SmoothOn 1 z s) (hx : x ∈ s) :
    packOut (cylinderEquation.operatorWithin 1 z s x) =
      firstW (pack ∘ z) s x + quadraticTerm (pack (z x)) (pack (z x)) := by
  rw [Q_apply]
  apply TangentialFiber.ext
  · intro i
    simp [split_curvature, first_curvature hs hz hx]
  · simp [split_dirac, first_dirac hs hz hx]

/-! ## Linearization -/

variable {dz : Configuration Cyl}

theorem first_line (hs : UniqueDiffOnLeaves s) (hz : SmoothOn 1 z s) (hdz : SmoothOn 1 dz s)
    (hx : x ∈ s) (t : ℝ) :
    firstW (pack ∘ (z + t • dz)) s x =
      firstW (pack ∘ z) s x + t • firstW (pack ∘ dz) s x := by
  have hd : diffWithin (z + t • dz) s x =
      diffWithin z s x + t • diffWithin dz s x := by
    let L := fst ℝ Z Z + t • snd ℝ Z Z
    change diffWithin (L ∘ fun y => (z y, dz y)) s x = _
    have hL : SmoothAt 1 L (z x, dz x) := smoothAt_id.clm L
    rw [diffWithin_comp_smoothAt hx hs hL ((hz x hx).prodMk (hdz x hx)), diff_selfModel,
      L.fderiv, diffWithin_prodMk hx hs (hz x hx) (hdz x hx)]
    rfl
  simp only [firstW, diffWithin_pack hs hx, hd, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, map_add, map_smul,
    BoundaryFiber.tan_add, BoundaryFiber.tan_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  abel

theorem hasDeriv_formula (u v : BoundaryFiber) (a b : TangentialFiber) :
    HasDerivAt (fun t : ℝ => (a + t • b) + quadraticTerm (u + t • v) (u + t • v))
      (b + (quadraticTerm u v + quadraticTerm v u)) 0 := by
  have h : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  apply HasDerivAt.add

  · simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  · simpa only [Function.comp_def, zero_smul, add_zero, add_comm (quadraticTerm v u) (quadraticTerm u v)] using
      (quadraticTerm.hasFDerivAt.comp_hasDerivAt 0 h).clm_apply h

public theorem formula : ∃ Q, Formula Q := by
  refine ⟨quadraticTerm, ?_, ?_⟩
  · intro s hs z hz x hx
    exact pack_op hs hz hx
  intro s hs z dz hz hdz x hx
  have h : HasDerivAt (fun t : ℝ => packOut (cylinderEquation.operatorWithin 1 (z + t • dz) s x))
      (packOut (cylinderEquation.linearizationWithin 1 z dz s x)) 0 := by
    refine packOut.hasFDerivAt.comp_hasDerivAt _
      (cylinderEquation.hasDerivAt_operatorWithin hx hs Bundle.regularWithin_one ?_ ?_ ?_)
    · exact (Bundle.smoothConfigWithin_one_iff (tangentBundle_flat Cyl)).mpr (hz x hx)
    · rw [Bundle.configDifferences_one (tangentBundle_flat Cyl), Bundle.smoothSectionWithin_one]
      exact hdz x hx
    · exact (Spinor.hasFDerivAt_moment _).differentiableAt
  apply h.unique
  apply HasDerivAt.congr_of_eventuallyEq
  · exact hasDeriv_formula (pack (z x)) (pack (dz x))
      (firstW (pack ∘ z) s x) (firstW (pack ∘ dz) s x)
  · filter_upwards with t
    have hr : SmoothOn 1 (z + t • dz) s := hz.add (hdz.const_smul t)
    rw [pack_op hs hr hx, first_line hs hz hdz hx]
    simp

end Yamabe.TorusCap.Boundary.Compactness.FourierAnalysis

end
end OAI

namespace OAI

namespace Yamabe.TorusCap.Boundary.Compactness
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
set_option autoImplicit false

/-- On a Hex cylinder, the ordinary monopole operator is the constant
coefficient first-order operator `firstW` plus a quadratic with constant
coefficients. Its linearization is obtained by formal differentiation. -/
public theorem formula : ∃ Q, Formula Q :=
  FourierAnalysis.formula

end Yamabe.TorusCap.Boundary.Compactness

end OAI
