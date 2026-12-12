module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffinePlotTransport
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyGerms
public import OAI.NumberTheory.Transcendence.IteratedPeriods.LocalBettiFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticReturns
public import OAI.NumberTheory.Transcendence.IteratedPeriods.SmoothLoci

import OAI.Topology.UniversalCover
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.IteratedPeriods.EvaluationField
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Expresses

/-!
# Lifting Betti loops to a plot with a comparison germ

The pullback of a covering carrying transported Betti frames gives an
analytic comparison germ at the source of an affine plot. The analytic
continuation along the affine loop gives a joint return of the two
comparison matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis Groups Curves Matrix Module Function Set
open scoped Matrix.Norms.Elementwise

theorem CohomologyFamily.exists_covering_sheet (h : FamilyCalibration)
    {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι} (X : CohomologyFamily B)
    {n : Type} [Fintype n] (e : X.Frame n) :
    ∃ (T : Type) (_ : TopologicalSpace T) (p : C(T,B.domain)),
      IsCoveringMap p ∧ Function.Surjective p ∧ Nonempty (X.Sheet n p) := by
  classical
  have := Analytic.CManifold.slc (ι → ℂ)
  have := B.isOpen_domain.stronglyLocallyContractibleSpace
  obtain ⟨P⟩ := OAI.Topology.exists_universalCover B.rationalPoint
  obtain ⟨b,_⟩ := ((h X).well n).exists_integral e (P.proj P.origin)
  obtain ⟨s,_⟩ := X.exists_sheet P.proj P.origin b
  exact ⟨P.Cover, P.top, P.proj, P.covering, P.surjective, ⟨s⟩⟩

namespace AffineLocusPlot

variable {ι κ n m : Type} [Fintype ι] [Fintype κ]
    [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {π : κ → ι} {P : CF} {x : ι → ℂ} {U : Set (ι → ℂ)}
    {B : RationalPrincipalOpen κ} {X : CohomologyFamily B} (Q : AffineLocusPlot P x U π B)

section Travel
open Filter _root_.Topology
variable (cal : FamilyCalibration) (v : FamilyVariation) (e : X.Frame m)

include cal v in
lemma exists_comparisonGerm {T : Type} [TopologicalSpace T] [LocallyPathConnectedSpace T]
    {u : C(T,B.domain)} (s : X.Sheet m u) (t : T) :
    ∃ d, ComparisonGerm (u t).val ((X.realization e (s.b t)).restrict _ id) d ∧
      ∀ᶠ w in 𝓝 t, (X.comparison e (s.b w)).val = d (u w).val := by
  obtain ⟨_,p,eq⟩ := s.exists_eventually_compatible_patch t
  obtain ⟨ht,hb⟩ := eq.self_of_nhds
  refine ⟨_, hb ▸ p.comparisonGerm cal v e ⟨_, ht⟩, ?_⟩
  filter_upwards [eq] with w he
  obtain ⟨hw,h⟩ := he
  rw [← h]
  exact congrArg Units.val (p.comparisonFamily_comparison e ⟨_,hw⟩).symm

include cal in
lemma comparison_mul_complexBettiTransport {y} (b : X.Mark m y) (l : πpath y y) :
    X.comparison e b * X.complexBettiTransport b b l = X.comparison e (X.transportFrame l b) := by
  -- cf. V.FrontierProof (transition step), Et.Boarding
  have hw := (cal X).well m
  refine (hw.displays ..).mp ?_
  let f : X.HB y ℚ →ₛₗ[algebraMap ℚ ℂ] X.HB y ℂ :=
    { X.castB y with map_smul' := fun a b =>
         (map_smul (X.castB y) a b).trans (algebraMap_smul ℂ _ _).symm }
  have a : Expresses (X.complexBettiTransport b b l).val _ _ :=
    (Expresses.toMatrix b b (X.transport ℚ l).toLinearMap).mapₛₗ f
  have d : Expresses (X.comparison e b).val _ _ := ⟨(hw.displays e b _).mpr rfl⟩
  intro i
  rw [X.transportFrame_apply]
  exact (a.trans d).eq i

include cal v in
lemma exists_jointAnalyticReturns [IsAlgClosed P] {c : (ι → ℂ) → Matrix n n ℂ}
    (hu : AlgebraicLocus.SmoothOpen P x U) (M : AnalyticCover (⟨x, hu.mem⟩ : U) c) :
    ∃ (b : X.Mark m (project Q Q.source)), ∃ d,
      ComparisonGerm (project Q Q.source).val ((X.realization e b).restrict _ id) d ∧
      ∀ l : πpath Q.source Q.source, ∃ g ∈ range M.loopMatrix,
        (g, X.complexBettiTransport b b (l.map (project Q))) ∈ jointAnalyticReturns x c (project Q Q.source).val d := by
  obtain ⟨T,_,p,cov,surj,⟨sheet⟩⟩ := X.exists_covering_sheet cal e
  let W := FiberProduct (project Q) p
  let r : C(W,Points Q) := ⟨_,continuous_subtype_val.fst⟩
  have het : IsLocalHomeomorph r := isLocalHomeomorph_fiberProduct_fst (project Q).continuous cov.isLocalHomeomorph
  let ket : C(W,T) := ⟨_,continuous_subtype_val.snd⟩
  let u := (project Q).comp r
  have hsq : p.comp ket = u := ContinuousMap.ext fun z => z.property.symm
  let s : X.Sheet m u := hsq ▸ sheet.pull ket
  have param := Q.hasAnalyticParametrizations.comp_isLocalHomeomorph het
  have := param.locallyPathConnectedSpace
  obtain ⟨y,hy⟩ := surj (project Q Q.source)
  let start : W := ⟨(Q.source, y),hy.symm⟩
  obtain ⟨d, interp, eq⟩ := exists_comparisonGerm cal v e s start
  have hol : AnalyticAlongPlots (Q.coordinates ∘ r) (fun w => (u w).val) := by
    intro _ _ _ _ h
    simp only [u, ContinuousMap.comp_apply, project_val]
    exact analyticAt_pi_iff.mpr (fun _ => (analyticAt_pi_iff.mp h.analyticAt) _)
  have hm : AnalyticAlongPlots (Q.coordinates ∘ r) (fun w => (X.comparison e (s.b w)).val) := by
    intro _ _ a f h
    obtain ⟨d',i',e'⟩ := exists_comparisonGerm cal v e s (f a)
    exact (i'.analytic.comp (f := fun z => (u (f z)).val) (hol h)).congr
      ((h.eventually_continuousAt.self_of_nhds.eventually e').mono fun _ k => k.symm)
  let b : X.Mark m (project Q Q.source) := s.b start
  refine ⟨b,d,interp,?_⟩
  rintro ⟨l⟩
  let f := l.map (project Q).continuous
  let g := cov.liftPath f y (f.source.trans hy.symm)
  have hg (t) : p (g t) = project Q (l t) :=
    congr_fun (cov.liftPath_lifts f _ _) _
  let finish : W := ⟨(Q.source, g 1), (congrArg (project Q) l.target.symm).trans (hg 1).symm⟩
  let a : Path start finish :=
    { toFun t := ⟨(l t,g t), (hg t).symm⟩
      source' := Subtype.ext (Prod.ext l.source (cov.liftPath_zero ..))
      target' := Subtype.ext (Prod.ext l.target rfl) }
  let l' := Path.Homotopic.Quotient.mk f
  have mv : X.transportFrame l' b = s.b finish := s.travels (.mk a)
  have sh : ReturnPlot (Q.coordinates ∘ r) start finish (fun w => (u w).val) (project Q Q.source).val d
      (X.complexBettiTransport b b l') := by
    refine ⟨hol, rfl, rfl, _, hm, eq, ?_⟩
    have init : (X.comparison e b).val = d (project Q Q.source).val := eq.self_of_nhds
    rw [← mv, ← init]
    exact congrArg Units.val (comparison_mul_complexBettiTransport cal e b l').symm
  refine M.exists_jointAnalyticReturn param ⟨a⟩ sh (a := Q.coordinates ∘ r)
    (fun h => h.analyticAt) Q.source_coordinates Q.source_coordinates (fun w => Q.coordinates_mem _) ?_
  intro w
  obtain ⟨_, ⟨hw,-⟩, -⟩ := hu.cover _ (Q.coordinates_mem (r w))
  have e (z : ι → ℂ) : z ∘ Sum.elim id π = Sum.elim z (z ∘ π) := by
    funext i; cases i <;> rfl
  simp only [u, ContinuousMap.comp_apply, Function.comp_apply, project_val, Q.source_coordinates, ← e]
  exact algLocus_comp (algLocus_anti (qbar_le_algClosed P) hw) _

end Travel

end AffineLocusPlot
end OAI.NumberTheory.Transcendence.IteratedPeriods
