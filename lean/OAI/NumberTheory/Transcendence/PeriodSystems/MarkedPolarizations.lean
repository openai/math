module

public import OAI.NumberTheory.Transcendence.PeriodSystems.PolarizationContinuation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricWeights
public import OAI.NumberTheory.Transcendence.PeriodSystems.LocalPresentations
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CellRecipe
import OAI.NumberTheory.Transcendence.PeriodSystems.PolarizationDescent
import OAI.NumberTheory.Transcendence.PeriodSystems.EquivariantFunctions
import OAI.NumberTheory.Transcendence.PeriodSystems.FrameTrivializations
import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricPolarizations
import OAI.NumberTheory.Transcendence.IteratedPeriods.PresentationContinuity
import OAI.NumberTheory.Transcendence.IteratedPeriods.PresentationHorizontal
import OAI.NumberTheory.Transcendence.IteratedPeriods.PresentationConjugation
import OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicCurvatureProof
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Countability
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Positivity
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.AnalyticHodge

/-!
# Polarizations of marked Hodge variations

Choose a polarizing form over a generic affine-coordinate field.
Analytic continuation extends the polarization to the marked base.
Its algebraic de Rham realization is unchanged across markings, which
gives compatibility with the Betti transitions.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open Analytic Geo.Analytic MatrixAnalytic Filter Matrix Groups IteratedPeriods
open PeriodRelations.Adelic.Polarization
open scoped _root_.Topology Matrix.Norms.Elementwise

attribute [local instance] MarkedBase.plots AffineProbe.plots MarkedBase.manifold

variable {W : MarkedBase} {n : Type} [DecidableEq n] [Fintype n]
    {m : W.Cover → MHS n} {P : AffineProbe W qbar} {X : P.Frame n} {R : SystemRecipe}

private theorem propagates_mem_polarizingSubspace (a : LocalPeriodPresentation (primitivePeriodFamilies R) P.eval X) (w : ℤ) (L : Lag n)
    (b : n ⊕ n → P.A) :
    PropagatesAlongHolomorphicDisks (fun v => P.eval v ∘ b ∈ prism w (X v) L) := by
  intro D o c f hol V big s hs z hz
  obtain ⟨ω, hω⟩ := a.exists_horizontal_connection
  have comparisons := a.continuous_gl
    (fun h => ⟨IsPrimitivePeriodFamily.cont h, IsPrimitivePeriodFamily.torus h⟩) P.continuous_eval
  have cont := Units.continuous_val.comp comparisons.1
  let B t := (dup (X (f t)).P (lamp w))⁻¹.val *ᵥ (P.eval (f t) ∘ b)
  have an : AnalyticOnNhd ℝ B D := by
    intro t ht
    have hp : IsAnalyticCoordinateParametrization P.eval f t :=
      (o.eventually_mem ht).mono fun _ hu => ⟨(hol hu).continuousAt,
        fun u => ((P.holAt_eval u _).comp (hol hu)).analyticAt⟩
    have cmp := (hω.analyticAt hp cont).restrictScalars (𝕜 := ℝ)
    exact (analytic_inv_GL (analytic_dup (lamp w) cmp)).matrix_mulVec
      (AnalyticAt.pi fun i => (hp.self_of_nhds.2 (b i)).restrictScalars)
  rw [prism, mem_glSub]
  change B z ∈ L
  -- As in paint_extend
  rw [← dotPerp_dotPerp L, mem_dotPerp]
  intro y hy
  rw [dotProduct_comm]
  exact Big.identity big s o c (fun _ h => analyticAt_const.dotProduct (an _ h))
    (fun _ _ => analyticAt_const)
    (fun t ht => mem_dotPerp.mp hy _ ((mem_glSub _ _).mp (hs t ht))) hz

private theorem exists_generic_polarizationPoint (a : LocalPeriodPresentation (primitivePeriodFamilies R) P.eval X)
    (hP : P.IsChart) (hne : Nonempty P.LiftedPoint)
    (h : IsHorizontalWithConstantRanks m) (w : ℤ) :
    ∃ u : P.LiftedPoint, ∀ L, DefinedOver ℚ (SetLike.coe L) →
      (IsPolarizingAt m w L (P.lift u) → ∀ t, IsPolarizingAt m w L t) ∧
      ∀ b, P.eval u ∘ b ∈ prism w (X u) L → ∀ v, P.eval v ∘ b ∈ prism w (X v) L := by
  have := hP.preconnected
  have : ConnectedSpace P.LiftedPoint := ⟨hne⟩
  have : CManifold P.LiftedPoint :=
    ⟨fun v => ⟨_, (hP.holIsoAt_lift v).hasDim_iff.mpr (hasDim_cdim _)⟩⟩
  have : Countable P.A := P.countable_coordinateRing
  let S := {L : Lag n // DefinedOver ℚ (SetLike.coe L)}
  have : Countable S := count_defined.to_subtype
  let clauses : S ⊕ (S × (n ⊕ n → P.A)) → P.LiftedPoint → Prop := Sum.elim
    (fun L v => IsPolarizingAt m w L.val (P.lift v))
    (fun p v => P.eval v ∘ p.2 ∈ prism w (X v) p.1.val)
  have pc (j) : PropagatesAlongHolomorphicDisks (clauses j) := by
    rcases j with L|⟨L,b⟩
    · intro D o c f hf
      exact propagates_polarizingSubspace h w L.val (D := D) o c (f := P.lift ∘ f)
        (fun _ hz => (hP.holIsoAt_lift _).holAt.comp (hf hz))
    · exact propagates_mem_polarizingSubspace a w L.val b
  obtain ⟨u, g⟩ := exists_point_of_countable_diskPropagation clauses pc
  refine ⟨u, fun L r => ⟨fun hu =>
    PropagatesAlongHolomorphicDisks.of_eventually (propagates_polarizingSubspace h w L) (x := P.lift u) ?_, fun b => g (.inr (⟨L,r⟩,b))⟩⟩
  filter_upwards [hP.isOpenEmbedding_lift.isOpen_range.eventually_mem (Set.mem_range_self u)]
  rintro _ ⟨v,rfl⟩
  exact g (.inl ⟨L,r⟩) hu v

theorem FramedPeriodSystem.Valid.hasGradedPolarizations_of_horizontal [GeometricWeightTheory] [GeometricSystemFacts] (acc : R.IsAccurate)
    {F : FramedPeriodSystem W n} (v : F.Valid) (a : F.HasLocalPresentations R)
    (e : ∀ t, F.torus t = (m t).action) (h : IsHorizontalWithConstantRanks m) :
    HasGradedPolarizations m F.shift := by
  intro w
  obtain ⟨P, hP, ⟨z, _⟩, X, frame⟩ :=
    v.exists_chart_isFrame W.field_le_qbar le_rfl (Classical.ofNonempty (α := W.Cover))
  have reads := v.read frame
  have writes := a.presentation frame
  obtain ⟨u, g⟩ := exists_generic_polarizationPoint writes hP ⟨z⟩ h w
  have le : qbar ≤ P.coordinateField u := fun _ hx =>
    (IntermediateField.adjoin qbar (Set.range (P.eval u))).algebraMap_mem ⟨_,hx⟩
  obtain ⟨L, p, d⟩ := exists_polarizing_subspace_definedOver (X := X u) (writes.geometricSystem acc le
    (fun b => IntermediateField.subset_adjoin qbar (Set.range (P.eval u))
      (Set.mem_range_self b))) w
  have M : (X u).HasMHS id (m (P.lift u)) :=
    ⟨congrFun ((reads.torus _).trans (e _)), fun _ => definedOver_top _⟩
  obtain ⟨allPoints, gm⟩ := g L p.defined
  rw [M.W_eq, reads.torus, e] at p
  have stable (s t : W.Cover) (eq : W.coveringPoint s = W.coveringPoint t) :
      glSub (dup (F.shift s t eq) 1) L = L := by
    obtain ⟨t', eq', E⟩ := v.valid.exists_shift_eq (P.lift u) _ _ eq
    rw [E]
    exact reads.shift_preserves_polarization w L u (fun t et => AffineProbe.Frame.polarization_eq_of_eval_eq w L u t et d
      (fun b hb => gm b hb t)) t' eq'
  obtain ⟨B, b⟩ := exists_shows p.defined
  refine ⟨B, fun t => Paint.form (allPoints p t) b, fun s t eq x hx y hy => ?_⟩
  simpa only [Units.val_one, one_mul] using
    Paint.compare (allPoints p s) b (F.shift s t eq) 1 (B.map (algebraMap ℚ ℂ))
      (by rw [stable]; exact b) hx hy

end OAI.NumberTheory.Transcendence.PeriodSystems
