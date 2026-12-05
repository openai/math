module

public import OAI.Yamabe.Manifolds.Riemannian.Families
public import OAI.Yamabe.Manifolds.Solder.FrameConnection
public import OAI.Yamabe.Manifolds.Bundle.ConnectionFamilies
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.Riemannian.TensorAlgebra
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.FamilyTensors
import OAI.Yamabe.Manifolds.Bundle.FamilyCurvature

namespace OAI

/-!
# LC in families

The regularity arguments for tangent LC (relative formula) and solder LC
(transport) work just as well in families, taking reference connection
constant in the parameter.
-/

public section

noncomputable section
namespace Yamabe.Manifolds

open Filter Set Topology Bundle
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Type*} [TopologicalSpace T] [Space T]
  {x : X} {s : Set X}

variable [RegularModel X ⊤] [FiniteDimensional ℝ E] {p : T}

lemma Riemannian.MetricFamilyWithin.cFam_leviCivitaWithin (n : ℕ∞) {g : T → Riemannian X}
    (hg : MetricFamilyWithin (n+1) g s p x) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    (tangentBundle X).ConnectionFamilyWithin n (fun q => (g q).leviCivitaWithin s) s p x := by
  obtain ⟨A,hA,hsymm⟩ := exists_symmetric_ref x
  have ha : (tangentBundle X).SmoothConnectionWithin n A s x := (hA.smoothConnectionWithin hx hs (regular_tangentBundle X x)).of_le le_top
  have hg₀ : (tangentBundle X).gram.RegularWithin ⊤ s x :=
    (regular_tangentBundle X).regularWithin.hom ((regular_tangentBundle X).regularWithin.hom regularWithin_one)
  have hb := (ha.gram hx hs (regular_tangentBundle X).regularWithin).connectionFamilyWithin.covariantDerivativeWithin
    (p := p) hx hs hg₀ (v := g) hg.smoothSectionWithin
  rw [← hom_pull] at hb
  refine ha.connectionFamilyWithin.of_sub ?_
  rw [ad_gl, ← hom_pull, ← hom_pull]
  refine ((hg.of_le le_self_add).christoffel hb).congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [hg.eventually_isGram,
    (tendsto_snd_famW p).eventually (hsymm.filter_mono nhdsWithin_le_nhds)]
    with z hz hsymm'
  exact sub_eq_of_eq_add' (Riemannian.leviCivitaWithin_eq_add hz A hsymm')

lemma Solder.RegularFamilyWithin.cFam_leviCivitaWithin (n : ℕ∞)
    {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [OrthogonalAction G V]
    {P : Bundle X G} {θ : T → Solder X V}
    (hθ : P.SolderFamilyWithin (n+1) θ s p x)
    (hfull : OrthogonalAction.FullLieAction G V) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin ⊤ s x) :
    P.ConnectionFamilyWithin n (fun q => (θ q).leviCivitaWithin P s) s p x := by
  obtain ⟨e,he⟩ := hθ.regularWithin.exists_lift
  have hv := hθ.smoothSectionWithin.congr_of_eventuallyEq_insert
    (g := fun z => (e (θ z.1 z.2)).toContinuousLinearMap)
    (hθ.2.mono fun _ hi => he _ hi)
  let ρ := OrthogonalAction.rot G V
  have ha := (hθ.metric.cFam_leviCivitaWithin n hx hs).transportWithin
    (u := fun q => e ∘ θ q) hx hs (regular_tangentBundle X).regularWithin (hP.push ρ) hv
  refine ConnectionFamilyWithin.of_push ρ _ hfull.leftInverse ?_ hx hs (hP.of_le le_top)
  refine ha.congr_of_eventuallyEq hx ?_
  filter_upwards [eventually_mem_nhdsWithin, hθ.eventually hx ((hP.of_le le_top).push ρ),
    (tendsto_snd_famW p).eventually hP.eventually] with z hz hθ' hP'
  exact (hθ'.of_le le_add_self).regularWithin.leviCivitaWithin_push_transport hfull hz hs (hP'.of_le le_top) he

lemma Riemannian.MetricFamilyWithin.smoothSectionWithin_curvatureWFam (n : ℕ∞) {g : T → Riemannian X}
    (hg : MetricFamilyWithin (n+1+1) g s p x) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    (((tangentBundle X).hom ((tangentBundle X).hom ((tangentBundle X).hom (tangentBundle X)))).pull Prod.snd).SmoothSectionWithin n
      (fun z => (g z.1).curvatureWithin s z.2) (Prod.snd ⁻¹' s) (p,x) := by
  have h := (hg.cFam_leviCivitaWithin (n+1) hx hs).curvatureWithin n hx hs (regular_tangentBundle X).regularWithin
  rw [ad_gl] at h
  rw [← hom_pull, ← hom_pull, ← hom_pull]
  exact smoothSectionWithin_curvatureWithin_of_curvatureWithin (g := fun z => g z.1) (p := Prod.snd) h

lemma Riemannian.MetricFamilyWithin.smoothWithin_scalarWFam (n : ℕ∞) {g : T → Riemannian X}
    (hg : MetricFamilyWithin (n+1+1) g s p x) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    SmoothWithin n (fun z : T × X => (g z.1).scalarWithin s z.2) (Prod.snd ⁻¹' s) (p,x) := by
  have hg' : MetricFamilyWithin n g s p x := hg.of_le (le_self_add.trans le_self_add)
  exact smoothWithin_scalarWithin_of_ricciWithin (g := fun z => g z.1) (p := Prod.snd) hg'
    (smoothSectionWithin_ricciWithin_of_curvatureWithin hg' (hg.smoothSectionWithin_curvatureWFam n hx hs))

namespace Riemannian

variable {g : T → Riemannian X}

lemma MetricFamilyAt.cFam_leviCivita (n : ℕ∞) (hg : MetricFamilyAt (n+1) g p x) :
    (tangentBundle X).ConnectionFamilyAt n (fun q => (g q).leviCivita) p x :=
  hg.cFam_leviCivitaWithin n (mem_univ _) uniqueDiffOnLeaves_univ

lemma MetricFamilyOn.cFam_leviCivitaWithin (n : ℕ∞) (hg : MetricFamilyOn (n+1) g s)
    (hs : UniqueDiffOnLeaves s) :
    (tangentBundle X).ConnectionFamilyOn n (fun q => (g q).leviCivitaWithin s) s :=
  fun q y hy => (hg q y hy).cFam_leviCivitaWithin n hy hs

lemma MetricFamily.cFam_leviCivita (n : ℕ∞) (hg : MetricFamily (n+1) g) :
    (tangentBundle X).ConnectionFamily n (fun q => (g q).leviCivita) :=
  fun q y => (hg q y).cFam_leviCivita n

lemma MetricFamilyAt.smoothAt_scalarFam (n : ℕ∞) (hg : MetricFamilyAt (n+1+1) g p x) :
    SmoothAt n (fun z : T × X => (g z.1).scalar z.2) (p,x) :=
  hg.smoothWithin_scalarWFam n (mem_univ _) uniqueDiffOnLeaves_univ

lemma MetricFamilyOn.smoothOn_scalarWFam (n : ℕ∞) (hg : MetricFamilyOn (n+1+1) g s)
    (hs : UniqueDiffOnLeaves s) :
    SmoothOn n (fun z : T × X => (g z.1).scalarWithin s z.2) (Prod.snd ⁻¹' s) :=
  fun z hz => (hg z.1 z.2 hz).smoothWithin_scalarWFam n hz hs

lemma MetricFamily.smooth_scalarFam (n : ℕ∞) (hg : MetricFamily (n+1+1) g) :
    Smooth n (fun z : T × X => (g z.1).scalar z.2) :=
  fun z => (hg z.1 z.2).smoothAt_scalarFam n

end Riemannian

namespace Solder

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [OrthogonalAction G V]
  {P : Bundle X G} {θ : T → Solder X V}

lemma RegularFamilyAt.cFam_leviCivita (n : ℕ∞) (hθ : P.SolderFamilyAt (n+1) θ p x)
    (hfull : OrthogonalAction.FullLieAction G V) (hP : P.RegularAt ⊤ x) :
    P.ConnectionFamilyAt n (fun q => (θ q).leviCivita P) p x :=
  RegularFamilyWithin.cFam_leviCivitaWithin n hθ hfull (mem_univ _) uniqueDiffOnLeaves_univ hP

lemma RegularFamilyOn.cFam_leviCivitaWithin (n : ℕ∞) (hθ : P.SolderFamilyOn (n+1) θ s)
    (hfull : OrthogonalAction.FullLieAction G V) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn ⊤ s) :
    P.ConnectionFamilyOn n (fun q => (θ q).leviCivitaWithin P s) s :=
  fun q y hy => (hθ q y hy).cFam_leviCivitaWithin n hfull hy hs (hP y hy)

lemma RegularFamily.cFam_leviCivita (n : ℕ∞) (hθ : P.SolderFamily (n+1) θ)
    (hfull : OrthogonalAction.FullLieAction G V) (hP : P.Regular ⊤) :
    P.ConnectionFamily n (fun q => (θ q).leviCivita P) :=
  fun q y => (hθ q y).cFam_leviCivita n hfull (hP y)

end Solder

end Yamabe.Manifolds

end

end

end OAI
