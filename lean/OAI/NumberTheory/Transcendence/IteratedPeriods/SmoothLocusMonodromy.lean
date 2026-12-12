module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ConnectedMonodromy
public import OAI.Analysis.AnalyticRetraction

import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineJacobian
import OAI.Analysis.PolynomialPatch

/-!
# Analytic retractions and loop matrices on smooth loci

Smooth points give local analytic retractions by the polynomial inverse
function theorem. Every analytic covering of a smooth open computes
the same set of loop matrices.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicLocus

open Set Function Filter _root_.Topology MvPolynomial OAI.Analysis

variable {ι : Type} [Fintype ι] {F : CF} {x : ι → ℂ} {U : Set (ι → ℂ)}

private theorem exists_coordinateRetraction {R : Type} [CommRing R] [Algebra F R]
    [Algebra.FormallySmooth F R] {κ : Type} [Fintype κ] {a : κ → R}
    (hs : Surjective (aeval (R := F) a)) {z : κ → ℂ} (hz : z ∈ coordinatePoints F a) :
    ∃ r, AnalyticAt ℂ r z ∧
      ∀ᶠ u in 𝓝 z, r u ∈ coordinatePoints F a ∧ (u ∈ coordinatePoints F a → r u = u) := by
  obtain ⟨t, v, -, vb, ve⟩ := exists_jacobian_patch hs hz
  exact OAI.Analysis.exists_analytic_retraction hz t v vb ve

private theorem pullback_coordinateRetraction {S : Set (ι → ℂ)} {T : Set (Option ι → ℂ)}
    {g : (ι → ℂ) → Option ι → ℂ} {y : ι → ℂ}
    (hg : AnalyticAt ℂ g y) (hgt : MapsTo g S T)
    (hs : MapsTo (fun v : Option ι → ℂ => v ∘ some) T S)
    (hi : ∀ v, g v ∘ some = v)
    {r : (Option ι → ℂ) → Option ι → ℂ} (hr : AnalyticAt ℂ r (g y))
    (he : ∀ᶠ v in 𝓝 (g y), r v ∈ T ∧ (v ∈ T → r v = v)) :
    ∃ r, AnalyticAt ℂ r y ∧ ∀ᶠ z in 𝓝 y, r z ∈ S ∧ (z ∈ S → r z = z) := by
  refine ⟨fun z => r (g z) ∘ some, ?_, ?_⟩
  · exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp (hr.comp hg) (some i)
  · filter_upwards [hg.continuousAt.eventually he] with z hz
    refine ⟨hs hz.1, fun hm => ?_⟩
    exact (congrArg (· ∘ some) (hz.2 (hgt hm))).trans (hi z)

private theorem exists_localizedCoordinateRetraction {p : MvPolynomial ι F}
    (sm : Algebra.Smooth F (LocalizedCoordinateRing F x p)) {y : ι → ℂ}
    (hy : y ∈ principalOpen F x p) :
    ∃ r : (Option ι → ℂ) → Option ι → ℂ, AnalyticAt ℂ r (graphWithInverse F p y) ∧
      ∀ᶠ u in 𝓝 (graphWithInverse F p y), r u ∈ coordinatePoints F (localizedGenerators F x p) ∧
        (u ∈ coordinatePoints F (localizedGenerators F x p) → r u = u) := by
  have hm : graphWithInverse F p y ∈ coordinatePoints F (localizedGenerators F x p) :=
    graphWithInverse_mem_coordinatePoints (F := F) (x := x) (d := p) hy
  have hs : Surjective (aeval (R := F) (localizedGenerators F x p)) :=
    aeval_localizedGenerators_surjective F x p
  exact @exists_coordinateRetraction F (LocalizedCoordinateRing F x p) _ _ sm.formallySmooth
    (Option ι) _ (localizedGenerators F x p) hs (graphWithInverse F p y) hm

private theorem exists_principalOpen_retraction {p : MvPolynomial ι F}
    (sm : Algebra.Smooth F (LocalizedCoordinateRing F x p)) {y : ι → ℂ}
    (hy : y ∈ principalOpen F x p) :
    ∃ r, AnalyticAt ℂ r y ∧
      ∀ᶠ z in 𝓝 y, r z ∈ principalOpen F x p ∧ (z ∈ principalOpen F x p → r z = z) := by
  obtain ⟨r, ra, re⟩ := exists_localizedCoordinateRetraction sm hy
  exact pullback_coordinateRetraction
    (analyticAt_graphWithInverse hy.2) (fun _ => graphWithInverse_mem_coordinatePoints)
    (fun _ => comp_some_mem_principalOpen) (fun _ => rfl) ra re


theorem SmoothOpen.hasLocalAnalyticRetractions (hu : SmoothOpen F x U) : HasLocalAnalyticRetractions U := by
  apply hasLocalAnalyticRetractions_of_eventually
  intro y hy
  obtain ⟨p, m, sub, sm⟩ := hu.cover y hy
  obtain ⟨r, ra, re⟩ := exists_principalOpen_retraction sm m
  refine ⟨r, ra, re.mono (fun _ hz => sub hz.1), ?_⟩
  have ev := (analyticAt_aeval p y).continuousAt.eventually_ne m.2
  filter_upwards [re.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    ev.filter_mono nhdsWithin_le_nhds] with z rz zu zn
  exact rz.2 ⟨hu.subset zu, zn⟩


variable {n : Type} [Fintype n] [DecidableEq n] {c : (ι → ℂ) → Matrix n n ℂ}

lemma SmoothOpen.monodromyMatrices_eq_range_loopMatrix (hu : SmoothOpen F x U)
    (M : AnalyticCover (⟨x,hu.mem⟩ : U) c) :
    monodromyMatrices F x c = range M.loopMatrix := by
  refine Subset.antisymm ?_ (fun _ h => ⟨U,hu,M,h⟩)
  rintro g ⟨W,hw,N,hg⟩
  obtain ⟨d, dx, du, -⟩ := hu.cover x hu.mem
  let f (z : W) := aeval z.val d
  have hol : AnalyticAlongPlots Subtype.val f := by
    intro i _ v φ hφ
    exact (analyticAt_aeval _ _).comp hφ.analyticAt
  exact N.range_loopMatrix_subset_of_ne_zero M hw.hasLocalAnalyticRetractions.hasAnalyticParametrizations rfl hol dx.2
    (fun z ne => du ⟨hw.subset z.prop, ne⟩) hg


end OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicLocus
