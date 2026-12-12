module

public import OAI.NumberTheory.Transcendence.Geo.RET.Spec
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-! # Riemann existence for connected sources -/

namespace OAI.NumberTheory.Transcendence.Analytic.FiniteRET

open AlgebraicGeometry CategoryTheory Limits Category Topology

variable [FiniteRET] {k : Type} [Field k] [IsAlgClosed k] [Countable k]
    {X : SFT (Sp k)} [Smooth X.π] {s : (Sp k).pt ℂ}
    {E : Type} [TopologicalSpace E] [T2Space E]

/-- A connected analytic cover of a smooth scheme lands in a single algebraic
component, where finite Riemann existence algebraizes it. -/
public theorem algebraize_connected_source [ConnectedSpace E]
    (f : E → X.pt s) (hp : IsProperMap f) (hl : IsLocalHomeomorph f) :
    ∃ (Y : SFT (Sp k)) (p : Y ⟶ X) (e : E ≃ₜ Y.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧ p.pt ∘ e = f := by
  let a := Classical.ofNonempty (α := E)
  let C := connectedComponent (f a).1.support
  let U : X.X.Opens := ⟨C, by
    have h := irreducibleComponent_mem_irreducibleComponents (f a).1.support
    rw [show C = _ from Scheme.connectedComponent_eq X.π.isDomain_os h mem_irreducibleComponent]
    exact (Scheme.isClopen_component X.π.isDomain_os h).isOpen⟩
  let Z := X.openSub U
  let j : Z ⟶ X := X.openImm U
  have : ConnectedSpace Z.X :=
    isConnected_iff_connectedSpace.mp (show _root_.IsConnected C from isConnected_connectedComponent)
  have : Smooth Z.π := by rw [← j.over]; infer_instance
  have r : Set.range j.hom = C := U.range_ι
  have : IsClosedImmersion j.hom :=
    .of_isPreimmersion _ (r.symm ▸ (show IsClosed C from isClosed_connectedComponent))
  have mem t : f t ∈ Set.range j.pt := by
    rw [j.mem_range_analytic_pt, r]
    have : Continuous (fun t => (f t).1.support) :=
      Scheme.pt.continuous_support.comp (continuous_subtype_val.comp hp.continuous)
    exact (isPreconnected_range this).subset_connectedComponent ⟨a,rfl⟩ ⟨t,rfl⟩
  choose g hg using mem
  have eq : j.pt ∘ g = f := funext hg
  have emb := j.isOpenEmbedding_pt s
  have cont := emb.isInducing.continuous_iff (f := g) |>.mpr (eq.symm ▸ hp.continuous)
  have cov := Curves.FinCovering.of_proper
    (isProperMap_of_comp_of_t2 cont emb.continuous (eq.symm ▸ hp))
    (.of_comp (eq.symm ▸ hl) emb.isLocalHomeomorph cont)
  obtain ⟨Y,p,e,fin,et,he⟩ := algebraize g cov.covering cov.finite_fiber
  refine ⟨Y,p ≫ j,e, ?_, ?_, funext fun t => ?_⟩
  · rw [SFT.comp_hom]
    infer_instance
  · rw [SFT.comp_hom]
    infer_instance
  rw [Function.comp_apply, SFT.pt_comp, ← hg, ← he]
  rfl


end OAI.NumberTheory.Transcendence.Analytic.FiniteRET
