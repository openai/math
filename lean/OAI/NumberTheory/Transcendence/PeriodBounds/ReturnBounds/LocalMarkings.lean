module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
public import Mathlib.RingTheory.RingHom.Etale
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Local homeomorphisms of marking spaces

Part of ReturnBounds (credits see Window); compare also
MarkedSystems.MarkWalk/WalkProof and the discrete argument
in Modularity.LLC.CPoints.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Analytic

variable {Y Z : Hall}

public lemma local_pt (Y : Hall) : IsLocalHomeomorph (fun x : Y.Pt => x.pt) := by
  have : NumberField Y.E := {}
  have : Finite ((Sp Y.E).pt ℂ) :=
    Finite.of_injective _ (Function.LeftInverse.injective Sp.pt_toRingHom)
  let m := Sp.map (algebraMap Y.E Y.A)
  let s := Sp.pt (algebraMap Y.E ℂ)
  have ho : IsOpen {x | m.pt x = s} :=
    (isOpen_discrete {s}).preimage m.continuous_pt
  have val : IsLocalHomeomorph (fun x : m.An s => x.val) :=
    ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact val.comp (Sol.ptHomeo _ _).isLocalHomeomorph

public lemma local_mark (Y : Hall) :
    IsLocalHomeomorph (fun x => Sp.pt (Y.loc x).toRingHom) :=
  (local_pt Y).comp Y.covering.isLocalHomeomorph

private lemma pt_eq (f : Hom Y Z) (x : Y.Pt) :
    (Sp.map f.ψ).pt x.pt = (f.pt x).pt := by
  simp only [Sol.pt]
  rw [Sp.map_pt,Sp.toRingHom_pt]
  rfl

public lemma local_hom (f : Hom Y Z) (hf : f.ψ.Etale) : IsLocalHomeomorph f.pt := by
  have : Etale (Sp.map f.ψ) := HasRingHomProperty.Spec_iff.mpr hf
  refine IsLocalHomeomorph.of_comp ?_ (local_pt Z) f.pt.continuous
  rw [show (fun x => Sol.pt x) ∘ f.pt = (Sp.map f.ψ).pt ∘ Sol.pt from (funext (pt_eq f)).symm]
  exact (Sp.map f.ψ).isLocalHomeomorph_pt.comp (local_pt Y)

public lemma local_pass (f : Pass Y Z) (hf : f.ψ.Etale) : IsLocalHomeomorph f.lift := by
  refine IsLocalHomeomorph.of_comp ?_ Z.covering.isLocalHomeomorph f.lift.continuous
  rw [show Z.loc ∘ f.lift = f.pt ∘ Y.loc from funext f.loc_lift]
  exact (local_hom f.toHom hf).comp Y.covering.isLocalHomeomorph

public lemma holo_of_etale {σ : Type} [Fintype σ]
    (f : Hom Y Z) (hf : f.ψ.Etale)
    {t : (σ → ℂ) → Y.Pt} {U : Set (σ → ℂ)} (ho : IsOpen U) (ht : ContinuousOn t U)
    (h : ∀ a, AnalyticOnNhd ℂ (fun x => f.pt (t x) a) U) :
    ∀ b, AnalyticOnNhd ℂ (fun x => t x b) U := by
  have : Etale (Sp.map f.ψ) := HasRingHomProperty.Spec_iff.mpr hf
  have hz : HolOn (fun x => (f.pt (t x)).pt) U :=
    (Sp.regOn_pt_iff ho).mpr fun a x hx => holAt_iff.mpr (h a x hx)
  have hp : HolOn (fun x => (t x).pt) U := by
    intro x hx
    have ct := (local_pt Y).continuous.continuousAt.comp
      (ht.continuousAt (ho.mem_nhds hx))
    refine (((Sp.map f.ψ).holIsoAt_pt _).holImmersionAt.regAt_comp_iff ct).mp ?_
    exact (hz hx).congr (Filter.Eventually.of_forall fun _ => (pt_eq f _).symm)
  exact fun b x hx => holAt_iff.mp ((Sp.regOn_pt_iff ho).mp hp b hx)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
