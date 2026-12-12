module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleCard
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Branches on disks in a finite étale cover

Enumerates all continuous lifts of a branch, also showing analyticity;
an affine wrapper. Adapts OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Crew (`branch`);
compare OAI.NumberTheory.Transcendence.IteratedPeriods.N.Height.SplittingStep.

Part of EtalePackets (sheet backing; *Arithmetic estimates* §§2, 4; *p-adic Schanuel* §6). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets

open OAI.NumberTheory.Transcendence.Analytic

variable {σ : Type} [Fintype σ] {R : Type} [CommRing R]
variable (A : Type) [CommRing A] [Algebra R A]
variable [Module.Finite R A] [Algebra.Etale R A]

private def point (p : R →+* ℂ) : Sol (algebraMap ℤ ℂ) R :=
  ⟨p, fun _ => by simp⟩

public theorem branches [IsDomain R] {D : Set (σ → ℂ)}
    (hne : D.Nonempty) (ho : IsOpen D) (hc : Convex ℝ D)
    (p : (σ → ℂ) → R →+* ℂ) (hp : ∀ x, AnalyticOnNhd ℂ (fun z => p z x) D) :
    ∃ b : Fin (Module.finrank R A) → (σ → ℂ) → A →+* ℂ,
      (∀ i x, AnalyticOnNhd ℂ (fun z => b i z x) D) ∧
      (∀ z ∈ D, Set.BijOn (fun i => b i z) Set.univ {f | ∀ x, f (algebraMap R A x) = p z x}) ∧
      (∀ v : (σ → ℂ) → A →+* ℂ, (∀ x, ContinuousOn (fun z => v z x) D) →
          (∀ z ∈ D, ∀ x, v z (algebraMap R A x) = p z x) → ∃! i, Set.EqOn v (b i) D) := by
  classical
  let d₀ : D := ⟨_, hne.some_mem⟩
  let clip (z : σ → ℂ) : D := if h : z ∈ D then ⟨z, h⟩ else d₀
  let g : C(D, Sol (algebraMap ℤ ℂ) R) :=
    ⟨fun z => point (p z), (Sol.continuous_iff _).mpr fun x =>
      continuousOn_iff_continuous_domRestrict.mp (hp x).continuousOn⟩
  have := hc.contractibleSpace hne
  have := ho.locallyPathConnectedSpace
  have cov := Sol.isCoveringMap_restrict R (B := A) (ι := algebraMap ℤ ℂ)
  let L := {F : C(D, Sol (algebraMap ℤ ℂ) A) // Sol.restrict R ∘ F = g}
  let ev (z : D) (F : L) : Sol (p z) A :=
    ⟨(F.1 z).toRingHom, fun x => DFunLike.congr_fun (congrFun F.2 z) x⟩
  have bij (z : D) : Function.Bijective (ev z) := by
    constructor
    · intro F F' e
      exact Subtype.ext (DFunLike.coe_injective (cov.eq_of_comp_eq F.1.continuous F'.1.continuous
        (F.2.trans F'.2.symm) z (Sol.ext (fun x => DFunLike.congr_fun e x))))
    · intro w
      obtain ⟨F, hz, hF⟩ :=
        (cov.existsUnique_continuousMap_lifts g z (point w.toRingHom) (Sol.ext w.commutes)).exists
      exact ⟨⟨F, hF⟩, Sol.ext fun x => DFunLike.congr_fun hz x⟩
  let := (p d₀).toAlgebra
  let equiv : L ≃ (A →ₐ[R] ℂ) :=
    (Equiv.ofBijective _ (bij d₀)).trans Sol.equivAlgHom
  let e : Fin (Module.finrank R A) ≃ L :=
    (Finite.equivFinOfCardEq (ReturnBounds.etale_card R A ℂ)).symm.trans equiv.symm
  let b i z := ((e i).1 (clip z)).toRingHom
  have eq (i) (z) (hz : z ∈ D) : b i z = (ev ⟨z, hz⟩ (e i)).toRingHom := by
    dsimp only [b, clip]
    rw [dite_eq_left hz]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i x z hz
    have holg (z : D) : HolAt g z :=
      Sol.regAt_iff.mpr (.of_forall fun w x =>
        (holAt_iff.mpr (hp x w w.2)).comp regAt_subtype_val)
    have hol : HolAt (e i).1 (clip z) := by
      apply ((Sol.holIsoAt_restrict R _).holImmersionAt.regAt_comp_iff
        (e i).1.continuous.continuousAt).mp
      rw [(e i).2]
      exact holg _
    have c : HolAt clip z := by
      apply RegAt.subtype_mk (f := fun y => (clip y : σ → ℂ))
      apply regAt_id.congr
      filter_upwards [ho.mem_nhds hz] with y hy
      simp [clip, hy]
    exact ((Sol.regAt_apply _ x).comp (hol.comp c)).analyticAt
  · intro z hz
    simp_rw [fun i => eq i z hz]
    refine ⟨fun i _ => (ev _ (e i)).commutes', fun i _ j _ h => e.injective
      ((bij _).1 (Sol.ext (fun x => DFunLike.congr_fun h x))), ?_⟩
    intro w hw
    obtain ⟨i, h⟩ := (bij ⟨z, hz⟩).2.comp e.surjective ⟨w, hw⟩
    exact ⟨i, trivial, congrArg Sol.toRingHom h⟩
  · intro v hv hw
    let F : L := ⟨⟨fun z => point (v z), (Sol.continuous_iff _).mpr fun x =>
      continuousOn_iff_continuous_domRestrict.mp (hv x)⟩, funext fun z => Sol.ext (hw z z.2)⟩
    refine ⟨e.symm F, fun z hz => ?_, ?_⟩
    · rw [eq _ z hz, e.apply_symm_apply]
      rfl
    · intro i hi
      apply e.injective
      rw [e.apply_symm_apply]
      apply (bij d₀).1
      exact Sol.ext fun x => DFunLike.congr_fun ((hi d₀.2).trans (eq i d₀ d₀.2)).symm x

end OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets
