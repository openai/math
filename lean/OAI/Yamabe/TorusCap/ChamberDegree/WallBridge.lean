module

public import OAI.Yamabe.TorusCap.ChamberDegree.SignedExterior
public import OAI.Yamabe.TorusCap.Chambers.Wall
import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorIdentities
import OAI.Yamabe.TorusCap.WallLaw
import OAI.Yamabe.TorusCap.FlagLowRoot
import OAI.Yamabe.TorusCap.SignedEulerDegree
import OAI.Yamabe.Degree.AbsoluteDegree
import OAI.Yamabe.TorusCap.ChamberDegree.RowIdentities
import OAI.Yamabe.TorusCap.LowModeAnalysis.Cubic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Flag degree transfer at singular axial parameters

This file applies the Fredholm Euler and wall formulas to abstract exterior
data. The results are used with constancy on a closed chamber to propagate
degrees in `OAI.Yamabe.TorusCap.ChamberDegree.Transfer`.

At a given axial parameter the weak and flag tests have the same underlying
problem except for the choice of boundary gauge group (connected centralizer
or fixed torus) and the finite-dimensional equations on discarded components:
the tuples of negative soft matter coordinates and negative soft transverse
connection coordinates. "Negative" is relative to the chamber, i.e., a
resonant matter weight outside `Chamber.plus`, respectively a resonant
root `LowModes.lowerAxis`. Associate products in the flag equation to isolate
these tuples; this is an equivariant target equivalence, so it preserves
optional absolute degree. It respects the complex structure, thus also
preserves the signed degree.

* `nonres_transfer`: at a point without matter resonance,
  Euler comparison applies directly between weak and flag equations.
* `wall_law`: at a point as in `Chambers.Wall` (one simple axis has
  central holonomy, and there is matter resonance), apply
  `matterWall` to compare the given incident chambers. Its guard
  hypothesis is control of weak solutions in `U` with nonnegative soft
  cubic, i.e., exactly the admitted solutions.

In the Euler comparison we carry both absolute (optional, propagating
definedness) and signed counts (with zero convention). For the wall
law only the signed count is used.
-/

namespace OAI

noncomputable section
open scoped ContDiff
open Yamabe.Gauge Yamabe.Monopole Yamabe.TorusCap.Chambers

namespace Yamabe.TorusCap.ChamberDegree.ExteriorData

variable (e : ExteriorData)

/-! ### Gauges and complex structures -/

section

open Yamabe.Manifolds

private lemma cenGauge_J (j : e.i.ComplexData gaugeTraceStructure traceStructure) (t : TorusAngles)
    (ξ : Lie (e.i.Group (parallelSubgroup t))) :
    (e.cenGauge t).dLie (j.gauge (parallelStructure t) ξ) =
      centralizerStructure t.roots ((e.cenGauge t).dLie ξ) := by
  rw [cenGauge, InteriorProblem.dLie_gw, InteriorProblem.dLie_gw, j.gauge_apply]

private lemma inc_J (j : e.i.ComplexData gaugeTraceStructure traceStructure) (t : TorusAngles)
    (ξ : Lie (e.i.Group torusSubgroup)) :
    (e.inc t).dLie (j.gauge parallelTorusStructure ξ) = j.gauge (parallelStructure t) ((e.inc t).dLie ξ) := by
  have h (η) : ((e.inc t).dLie η).1 =
      (η.1.1, (CentralizerGroup.incl (Finset.empty_subset t.roots)).dLie η.1.2) := by
    erw [inc, LiePullback.dLie_lift, SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply,
      diagGauge, InteriorProblem.dLie_gi, InteriorProblem.dLie_gw]
  apply Subtype.ext
  rw [h, j.gauge_apply, j.gauge_apply, h]
  exact Prod.ext rfl (incl_centralizerStructure _ _)

end

/-! ### LowModes components of the trace -/

/-- Gauge action in the weak test. -/
private abbrev weakAct (t : TorusAngles) := e.i.constrainedAction (parallelSubgroup t)

/-- Target action in the weak test. -/
private abbrev weakRep (t : TorusAngles) := e.i.constrainedRepresentation (weakBoundaryTarget t)

/-- Equation in the weak test. -/
private abbrev weakF (t : TorusAngles) := e.i.equationWithTrace (weakRow t)

/-- Trace displacement from the reference flat. -/
private def disp (t : TorusAngles) (x : e.i.Configurations) : TangentialTrace :=
    e.i.traceMap x - referenceTrace t

private def z (t : TorusAngles) (x : e.i.Configurations) : ComplexAdjoint :=
    TangentialTrace.transverseProjection t (disp e t x)

private def w (t : TorusAngles) (x : e.i.Configurations) : Spinor :=
    TangentialTrace.spinorProjection t (disp e t x)

variable (he : e.DegreeHypotheses)
include he

private lemma disp_smooth (t : TorusAngles) : ContDiff ℝ ∞ (disp e t) :=
  he.good.contDiff_tr.sub contDiff_const

private lemma z_smooth (t : TorusAngles) : ContDiff ℝ ∞ (z e t) :=
  (LowModes.transverseSpace t).subtypeL.contDiff.comp ((TangentialTrace.transverseProjection t).contDiff.comp (disp_smooth e he t))

private lemma w_smooth (t : TorusAngles) : ContDiff ℝ ∞ (w e t) :=
  (LowModes.spinorSpace t).subtypeL.contDiff.comp ((TangentialTrace.spinorProjection t).contDiff.comp (disp_smooth e he t))

private lemma disp_eqv (t : TorusAngles) (g : e.i.Group (parallelSubgroup t))
    (x : e.i.Configurations) :
    disp e t ((weakAct e t).act g x) =
      traceGaugeAction.lin (parallelInclusion t (e.cenGauge t g)) (disp e t x) := by
  have h := he.good.tr_action (e.i.gi (parallelSubgroup t) g) x
  rw [show e.i.gaugeTrace (e.i.gi (parallelSubgroup t) g) = parallelInclusion t (e.cenGauge t g) from g.cond] at h
  unfold disp
  rw [show e.i.traceMap ((weakAct e t).act g x) = _ from h]
  exact parallelInclusion_act_sub ..

private lemma z_eqv (t : TorusAngles) (g : e.i.Group (parallelSubgroup t)) (x : e.i.Configurations) :
    z e t ((weakAct e t).act g x) =
      ComplexAdjoint.gauge (e.cenGauge t g).val (z e t x) := by
  unfold z
  rw [disp_eqv e he, TangentialTrace.transverseProjection_equiv, LowModes.transverseRepresentation_coe]

private lemma w_eqv (t : TorusAngles) (g : e.i.Group (parallelSubgroup t)) (x : e.i.Configurations) :
    w e t ((weakAct e t).act g x) =
      Spinor.gauge (e.cenGauge t g).val (w e t x) := by
  unfold w
  rw [disp_eqv e he, TangentialTrace.spinorProjection_equiv, LowModes.spinorRepresentation_coe]

/-! ### Reordering the flag equation -/

private abbrev auxEquiv (c : Chamber) (t : TorusAngles) :
    (e.i.EquationSpace × FlagD c t) ≃L[ℝ] (e.i.EquationSpace × WeakBoundaryTarget t) × LowModes.LowSpinor c t × LowModes.LowTransverse t :=
  (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm

omit he in
private lemma reorder (c : Chamber) (t : TorusAngles) (x : e.i.Configurations) :
    auxEquiv e c t (e.i.equationWithTrace (flagRow c t) x) =
      (weakF e t x, LowModes.wLow c t (w e t x), LowModes.zLow t (z e t x)) := by
  rw [InteriorProblem.equationWithTrace, flagRow_apply]
  rfl

/-! ### Spinor-nonresonant point -/

/-- At a matter-nonresonant parameter, flagging has Euler multiplier
`2` per simple axis with central holonomy. -/
public theorem nonres_transfer (t : TorusAngles) (c : Chamber)
    (hc : t ∈ c.cell) (hn : t.res = ∅) :
    e.flagDegree c t = (e.weakDegree t).map ((2 ^ t.roots.card) * ·) ∧
    ∀ j, e.signedFlagDegree j c t = 2 ^ t.roots.card * e.signedWeakDegree j t := by
  -- Append just the negative-root z coordinates to the weak equation.
  let q : e.i.Configurations → LowModes.LowTransverse t := fun x => LowModes.zLow t (z e t x)
  have hq : Degree.Equivariant ((weakAct e t).pull (e.inc t))
      ((LowModes.lowTransverseRepresentation t).pull e.diagGauge) q := by
    intro g x
    change LowModes.zLow t (z e t ((weakAct e t).act (e.inc t g) x)) =
      (LowModes.lowTransverseRepresentation t).lin (e.diagGauge g) (LowModes.zLow t (z e t x))
    rw [z_eqv e he, e.cenGauge_inc]
    exact LowModes.zLow_gauge t (e.diagGauge g) _
  have hs : ContDiff ℝ ∞ q := (LowModes.zLow t).contDiff.comp (z_smooth e he t)
  obtain ⟨_, hw⟩ := he.fredholm_weak t
  obtain ⟨ep, hj⟩ := (he.flagSide t).eulerZLow (t := t)
  -- The extra tuple of matter coordinates in the flag equation is empty.
  let : Unique (LowModes.LowSpinor c t) := ⟨⟨0⟩, fun _ => (LowModes.subsingleton_LowSpinor c hn).elim _ _⟩
  let drop : (LowModes.LowSpinor c t × LowModes.LowTransverse t) ≃L[ℝ] LowModes.LowTransverse t :=
    ContinuousLinearEquiv.uniqueProd ℝ _ _
  let reassoc : (e.i.EquationSpace × FlagD c t) ≃L[ℝ] (e.i.EquationSpace × WeakBoundaryTarget t) × LowModes.LowTransverse t :=
    (auxEquiv e c t).trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr drop)
  obtain ⟨_, hf⟩ := he.fredholm_flag c t
  have hr (x : e.i.Configurations) :
      reassoc (e.i.equationWithTrace (flagRow c t) x) = (weakF e t x, q x) := by
    dsimp only [reassoc]
    rw [ContinuousLinearEquiv.trans_apply, reorder]
    rfl
  -- Target actions agree by construction:
  -- the weak rep restricts along inc and the soft reps pull along diagGauge.
  constructor
  · refine Eq.trans ?_ (ep.absDegree?_flag (A := e.U t)
      hw hq hs (he.isolatedLocus_weakSol hc.1 hn))
    exact Degree.absDegree?_zeros_post (A := e.U t)
      hf (he.isolatedLocus_with_constraint c hc) reassoc (fun _ _ => rfl) hr
  · intro j
    have hp (ξ) : ep.p (j.gauge (parallelStructure t) ξ) = discardedRootStructure t (ep.p ξ) := by
      funext i
      rw [discardedRootStructure_apply]
      refine hj _ _ ?_ i
      rw [cenGauge_J, CentralizerGroup.dLie_sub]
      exact coe_centralizerStructure _ _
    have h := ep.signedDegree_flag (A := e.U t)
      hw hq hs (he.isolatedLocus_weakSol hc.1 hn)
      (he.symbol_weak j t) (inc_J e j t) hp
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    refine Eq.trans ?_ h
    exact Degree.complexDegree_zeros_post (A := e.U t)
      hf (he.isolatedLocus_with_constraint c hc) reassoc (fun _ _ => rfl) hr
      (he.symbol_flag j c t) (fun _ => rfl)

/-! ### Guard for the wall result -/

omit he in
private lemma guard_eq_admitted (t : TorusAngles) (ht : t ∈ alcove) :
    e.U t ∩ {x | weakF e t x = 0 ∧ 0 ≤ lowModeCubic (z e t x) (w e t x)} =
      {x | e.Admitted t x} := by
  ext x
  rw [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_ofPred, ExteriorData.Admitted, supported_iff]
  constructor
  · rintro ⟨hx, hf, hc⟩
    exact ⟨ht, hx, congrArg Prod.fst hf, congrArg Prod.snd hf, hc⟩
  · rintro ⟨_, hx, hf, hw, hc⟩
    exact ⟨hx, Prod.ext hf hw, hc⟩

private lemma guard_ok (t : TorusAngles) (ht : t ∈ alcove) :
    WallGuard (weakAct e t)
      {x | weakF e t x = 0 ∧ 0 ≤ lowModeCubic (z e t x) (w e t x)}
      (e.U t) where
  stable := by
    obtain ⟨_, hw⟩ := he.fredholm_weak t
    rintro g x ⟨hx, hf, hc⟩
    refine ⟨he.stable ht g hx, ?_, ?_⟩
    · unfold weakF at hf ⊢
      rw [hw.equiv, hf, map_zero]
    · rwa [z_eqv e he, w_eqv e he, lowModeCubic_gauge]
  free := by
    rw [guard_eq_admitted e t ht]
    exact fun _ hx => he.free hx
  compact := by
    rw [guard_eq_admitted e t ht]
    exact he.admitted_compact t
  isol _ hx := ((he.isOpen_U ht).eventually_mem hx.1).mono fun _ hy _ => hy

/-! ### Spinor-resonant point -/

variable (j : e.i.ComplexData gaugeTraceStructure traceStructure)

private theorem flag_eq (c : Chamber) (t : TorusAngles) (hc : t ∈ c.cell) :
    let f := fun x =>
      (weakF e t x, LowModes.wLow c t (w e t x), LowModes.zLow t (z e t x))
    e.signedFlagDegree j c t =
      Degree.complexDegree ((weakAct e t).pull (e.inc t))
        (((weakRep e t).pull (e.inc t)).prod
          (((LowModes.lowSpinorRepresentation c t).prod (LowModes.lowTransverseRepresentation t)).pull e.diagGauge))
        f (Degree.zeros f (e.U t))
        (j.gauge parallelTorusStructure) j.fieldStructure ((j.equationStructure.prod (weakStructure t)).prod ((discardedSpinorStructure c t).prod (discardedRootStructure t))) := by
  obtain ⟨_, hf⟩ := he.fredholm_flag c t
  exact Degree.complexDegree_zeros_post (A := e.U t)
    hf (he.isolatedLocus_with_constraint c hc)
    (auxEquiv e c t) (fun _ _ => rfl) (reorder e c t)
    (he.symbol_flag j c t) (fun _ => rfl)

/-- Wall relation for the signed counts. -/
public theorem wall_law (u : Wall) :
    WallLaw u (fun i => e.signedFlagDegree j (u.sector i) u.t) := by
  obtain ⟨_, hw⟩ := he.fredholm_weak u.t
  rw [funext (fun i => flag_eq e he j (u.sector i) u.t (u.incident i))]
  exact matterWall (u := u) (he.flagSide u.t) hw
    (z e u.t) (w e u.t) (z_smooth e he u.t) (w_smooth e he u.t)
    (fun x => (TangentialTrace.transverseProjection u.t (disp e u.t x)).property)
    (fun x => (TangentialTrace.spinorProjection u.t (disp e u.t x)).property)
    (z_eqv e he u.t) (w_eqv e he u.t)
    (guard_ok e he u.t u.t_mem.1)
    (he.symbol_weak j u.t) (inc_J e j u.t) (cenGauge_J e j u.t)

end Yamabe.TorusCap.ChamberDegree.ExteriorData

end

end OAI
