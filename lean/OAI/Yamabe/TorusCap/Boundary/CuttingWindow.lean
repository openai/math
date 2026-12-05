module
public import OAI.Yamabe.TorusCap.Boundary.CuttingGerm
public import OAI.Yamabe.TorusCap.InteriorProblem
public import OAI.Yamabe.TorusCap.FourierFiber
public import OAI.Yamabe.Gauge.SobolevOrder
public import OAI.Yamabe.Boundary.TraceDef
public import OAI.Yamabe.Sobolev.Modes
public import Mathlib.Topology.Algebra.ContinuousAffineMap

namespace OAI

/-!
Describe one side of the cut using a "window" that sees from global Sobolev
fields into the equation germs on the cylinder. A window needn't encode any
global features beyond those fields and their jets. Constructing it on each
piece lets all triangular calculations be done away from bundle internals,
without manipulating changes of chart or reference fields.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Cutting

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Sobolev Yamabe.Boundary Jet Yamabe.Gauge Filter

variable {p : BoundaryAction}

abbrev M := gaugeOrder
abbrev Op := Spinor →L[ℝ] Spinor

/-- Data shared by the two windows, including cylinder equation coefficients
and boundary readouts. -/
structure Frame (p : BoundaryAction) where
  J : Fin 3 → BoundaryFiber →L[ℝ] TangentialFiber
  e : Fin 3 → (Fin 3 → ℝ)
  B : BoundaryFiber →L[ℝ] BoundaryFiber →L[ℝ] TangentialFiber
  σ : GaugeAlgebra →L[ℝ] Op
  injective : Function.Injective σ
  br : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra
  tr : p.TraceSpace ≃L[ℝ] Trace (M+1) TangentialFiber
  gauge : p.GaugeGroup → Trace (M+2) Op
  infinitesimal : Lie p.GaugeGroup ≃L[ℝ] Trace (M+2) GaugeAlgebra

/-- Readout to the cylinder in the collar trivialization, and its jets. -/
structure JetTraces (i : InteriorProblem p) where
  side : Side
  fieldsOnCollar : i.Configurations → TorusCylinder → BoundaryFiber
  outputsOnCollar : i.EquationSpace → TorusCylinder → TangentialFiber
  gaugesOnCollar : i.GaugeGroup → TorusCylinder → Op
  lieFieldsOnCollar : Lie i.GaugeGroup → TorusCylinder → GaugeAlgebra
  configurationJets (k : ℕ) : i.Configurations →ᴬ[ℝ] Trace (M+1-k) BoundaryFiber
  outputJets (k : ℕ) : i.EquationSpace →L[ℝ] Trace (M-k) TangentialFiber
  gaugeJets (k : ℕ) : i.GaugeGroup → Trace (M+2-k) Op
  lieJets (k : ℕ) : Lie i.GaugeGroup →L[ℝ] Trace (M+2-k) GaugeAlgebra

namespace JetTraces
variable {i : InteriorProblem p} (a : JetTraces i)

def tangentialJet (k : ℕ) : i.Configurations →ᴬ[ℝ] Trace (M+1-k) TangentialFiber :=
  (Modes.map BoundaryFiber.tanL).toContinuousAffineMap.comp (a.configurationJets k)

def normalJet (k : ℕ) : i.Configurations →ᴬ[ℝ] Trace (M+1-k) GaugeAlgebra :=
  (Modes.map BoundaryFiber.normalL).toContinuousAffineMap.comp (a.configurationJets k)

def normalField (x : i.Configurations) (z : TorusCylinder) : GaugeAlgebra :=
    BoundaryFiber.normalL (a.fieldsOnCollar x z)

def normalVariation (x : i.Configurations) (ξ : Lie i.GaugeGroup) :
    TorusCylinder → GaugeAlgebra := a.normalField (i.action.velocity x ξ) - a.normalField 0

structure TraceConditions (f : Frame p) : Prop where
  field_regular (x) : SobolevGerm (M+1) a.side (a.fieldsOnCollar x)
  gauge_regular (g) : SobolevGerm (M+2) a.side (a.gaugesOnCollar g)
  lie_regular (ξ) : SobolevGerm (M+2) a.side (a.lieFieldsOnCollar ξ)
  field_jet_coeff (x) (k) : k < M+1 → (a.configurationJets k x).coef = coeff a.side (a.fieldsOnCollar x) k
  output_jet_coeff (y) (k) : k < M → (a.outputJets k y).coef = coeff a.side (a.outputsOnCollar y) k
  gauge_jet_coeff (g) (k) : k < M+2 → (a.gaugeJets k g).coef = coeff a.side (a.gaugesOnCollar g) k
  lie_jet_coeff (ξ) (k) : k < M+2 → (a.lieJets k ξ).coef = coeff a.side (a.lieFieldsOnCollar ξ) k
  field_jet_surjective : Function.Surjective (fun x => fun k : Fin (M+1) => a.configurationJets k x)
  lie_jet_surjective : Function.Surjective (fun ξ => fun k : Fin (M+2) => a.lieJets k ξ)
  field_trace (x) : a.tangentialJet 0 x = f.tr (i.traceMap x)
  gauge_trace (g) : a.gaugeJets 0 g = f.gauge (i.gaugeTrace g)
  lie_trace (ξ) : a.lieJets 0 ξ = f.infinitesimal (i.gaugeTrace.dLie ξ)
  inv (g) : ∀ᶠ z in nb a.side, (a.gaugesOnCollar g z) * (a.gaugesOnCollar (g⁻¹) z) = 1
  evolution (x) : Evolution BoundaryFiber.tanL f.J f.e f.B a.side (a.fieldsOnCollar x) (a.outputsOnCollar (i.equation x))
  gauge (x g) : Transport f.σ a.side (a.gaugesOnCollar g) (a.normalField x) (a.normalField (i.action.act g x))
  velocity (x ξ) : Velocity f.br a.side (a.lieFieldsOnCollar ξ) (a.normalField x) (a.normalVariation x ξ)

abbrev NormalTrace (k : Fin (M+1)) := Trace (M+1-k.val) GaugeAlgebra
abbrev TangentialTraceSpace (k : Fin (M+1)) := Trace (M+1-k.val) TangentialFiber

/-- Reindex without changing coefficients. -/
def shift {m m' : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : m = m') :
    Trace m E →L[ℝ] Trace m' E :=
  by subst m'; exact ContinuousLinearMap.id ℝ (Trace m E)

theorem coef_shift {m m' : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : m = m') (x : Trace m E) : (shift h x).coef = x.coef := by
  subst m'
  rfl

theorem tangentialJet_coeff (k x) :
    (a.tangentialJet k x).coef = fun u => ((a.configurationJets k x).coef u).tan := by
  change (Modes.map BoundaryFiber.tanL _).coef = _
  rw [Modes.coef_map]
  funext u
  exact BoundaryFiber.tanL_apply _

theorem normalJet_coeff (k x) :
    (a.normalJet k x).coef = fun u => ((a.configurationJets k x).coef u).normal := by
  change (Modes.map BoundaryFiber.normalL _).coef = _
  rw [Modes.coef_map]
  funext u
  exact BoundaryFiber.normalL_apply _

namespace TraceConditions
variable {a} {f : Frame p} (ha : a.TraceConditions f)
include ha

theorem coefT (x) (k) (hk : k < M+1) :
    (a.tangentialJet k x).coef = fun u => BoundaryFiber.tanL (coeff a.side (a.fieldsOnCollar x) k u) := by
  rw [a.tangentialJet_coeff, ha.field_jet_coeff x k hk]
  funext u
  rw [BoundaryFiber.tanL_apply]

theorem coefN (x) (k) (hk : k < M+1) :
    (a.normalJet k x).coef = coeff a.side (a.normalField x) k := by
  change (Modes.map BoundaryFiber.normalL (a.configurationJets k x)).coef = _
  rw [Modes.coef_map, ha.field_jet_coeff x k hk]
  exact ((ha.field_regular x).coeff_clm BoundaryFiber.normalL hk).symm

theorem regN (x) : SobolevGerm (M+1) a.side (a.normalField x) :=
  (ha.field_regular x).clm BoundaryFiber.normalL

theorem regV (x ξ) : SobolevGerm (M+1) a.side (a.normalVariation x ξ) :=
  (ha.regN _).sub (ha.regN _)

theorem coefV (x ξ) (k) (hk : k < M+1) :
    ((a.normalJet k).contLinear (i.action.velocity x ξ)).coef = coeff a.side (a.normalVariation x ξ) k := by
  have e (v) : (a.normalJet k).contLinear v = a.normalJet k v - a.normalJet k 0 := by
    have : (a.normalJet k).contLinear (v - 0) = _ := (a.normalJet k).contLinear_map_vsub v 0
    simpa using this
  rw [e, Modes.coef_sub, ha.coefN _ k hk, ha.coefN _ k hk]
  exact ((ha.regN _).coeff_sub (ha.regN _) hk).symm

theorem onto (nt : ∀ k, NormalTrace k) (tt : ∀ k, TangentialTraceSpace k) :
    ∃ x, (∀ k : Fin (M+1), a.normalJet k.val x = nt k) ∧ (∀ k : Fin (M+1), a.tangentialJet k.val x = tt k) := by
  obtain ⟨x, hx⟩ := ha.field_jet_surjective
    (fun k => Modes.map BoundaryFiber.ofNormal (nt k) + Modes.map BoundaryFiber.ofTan (tt k))
  have eq (k : Fin (M+1)) : a.configurationJets k x = _ := congrFun hx k
  refine ⟨x, fun k => Modes.coef_injective ?_, fun k => Modes.coef_injective ?_⟩
  · rw [a.normalJet_coeff, eq]
    funext u
    simp
  · rw [a.tangentialJet_coeff, eq]
    funext u
    simp

/-- Infinitesimal Dirichlet gauge adjusting the normal jet at index k and
fixing all lower indices, regardless of the field. -/
theorem adjust (k : Fin (M+1)) (d : NormalTrace k) :
    ∃ ξ, i.gaugeTrace.dLie ξ = 0 ∧ ∀ x,
      (a.normalJet k).contLinear (i.action.velocity x ξ) = d ∧
      ∀ j : Fin (M+1), j < k → (a.normalJet j).contLinear (i.action.velocity x ξ) = 0 := by
  let ds : ∀ j : Fin (M+2), Trace (M+2-j.val) GaugeAlgebra :=
    Pi.single k.succ (shift (by simp) (-d))
  obtain ⟨ξ, hξ⟩ := ha.lie_jet_surjective ds
  have eq (j : Fin (M+2)) : a.lieJets j ξ = ds j := congrFun hξ j
  have zero (j : ℕ) (hj : j ≤ k.val) : a.lieJets j ξ = 0 := by
    let l : Fin (M+2) := ⟨j, by omega⟩
    have ne : l ≠ k.succ := ne_of_lt (show l.val < k.succ.val from Nat.lt_succ_of_le hj)
    exact (eq l).trans (Pi.single_eq_of_ne ne _)
  have low (j : ℕ) (hj : j ≤ k.val) : coeff a.side (a.lieFieldsOnCollar ξ) j = 0 := by
    rw [← ha.lie_jet_coeff ξ j (by omega), zero j hj, Modes.coef_zero]
  refine ⟨ξ, f.infinitesimal.injective ?_, fun x => ?_⟩
  · rw [← ha.lie_trace, zero _ (by omega), map_zero]
  have lead (j : Fin (M+1)) (hj : j ≤ k) :
      ((a.normalJet j).contLinear (i.action.velocity x ξ)).coef = -(a.lieJets j.succ ξ).coef := by
    rw [ha.coefV _ _ _ j.isLt, ha.lie_jet_coeff _ _ j.succ.isLt]
    exact (ha.velocity x ξ).leading (ha.lie_regular ξ) (ha.regN x) j.isLt
      (fun l hl => low l (hl.trans hj))
  constructor
  · apply Modes.coef_injective
    rw [lead _ le_rfl, eq]
    unfold ds
    rw [Pi.single_eq_same, coef_shift, Modes.coef_neg, neg_neg]
  · intro j hj
    apply Modes.coef_injective
    rw [lead _ hj.le, zero j.succ hj, Modes.coef_zero, Modes.coef_zero, neg_zero]

end TraceConditions
end JetTraces
end Yamabe.TorusCap.Boundary.Cutting

end

end

end OAI
