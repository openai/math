module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Ambient
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
import OAI.NumberTheory.Transcendence.Geo.Affine.VertexLemmas
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.InductionProof
import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
import OAI.NumberTheory.Transcendence.Geo.Betti.SubClosed
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! # Resolving the ambient pair
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open PairVertex Betti Set SFT

private lemma sec_inj (R : Type) [Ring R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (p : C(Y, X)) (σ : C(X, Y)) (e : ∀ x, p (σ x) = x)
    (B : Set X) (n : ℤ) :
    Function.Injective (subPull R p (mapsTo_preimage p B) n) := by
  have h : MapsTo σ B (p ⁻¹' B) := by
    intro x hx
    rwa [mem_preimage, e]
  have eq : p.comp σ = .id _ := ContinuousMap.ext e
  refine Function.LeftInverse.injective (g := subPull R σ h n) fun x => ?_
  rw [subPull_comp_apply]
  simp [eq]

variable {K : Type} [Field K] [CharZero K]
    {s : K →+* ℂ} {F : Type} [Field F]
    {st : Stabilization s F} {P : PairVertex K → Prop}

private lemma qp_case (jou : WeakJouanolou)
    (hp : Propagates st P) (hm : OnMarked s P)
    (V : PairVertex K)
    (hq : IsQuasiProjective V.X.π) (hc : PathConnectedSpace (V.X.pt (Sp.pt s)))
    {ι : Type} {D : ι → V.X.X.IdealSheafData} (hs : V.X.π.SNC D)
    (hd : range V.i.hom = ⋃ i, ((D i).support : Set V.X.X)) :
    P V := by
  obtain ⟨A,p,σ,sm,ha,hc',e⟩ := jou s V.X
  apply hp.of_subPull p (sec_inj F _ σ e _ _)
  intro B j _ rj
  refine hm _ (D := fun i => (D i).comap p.hom) ⟨ha,hc', ?_, ?_⟩
  · exact p.over ▸ hs.precomp p.hom
  · refine rj.trans ?_
    rw [hd, preimage_iUnion]
    refine iUnion_congr fun i => ?_
    rw [Scheme.IdealSheafData.support_comap]
    rfl

theorem MarkedReduction.assemblyStep :
    Resolution → BettiExcision → WeakJouanolou → AmbientReduction → MarkedReduction := by
  intro _ _ jou ambient K _ _ s F _ st P hp hm
  apply ambient hp
  intro V sm ha hc
  let z := Sp.pt s
  have qp : IsQuasiProjective V.X.π := .of_affine _
  let u : V.X.X.Opens := ⟨(range V.i.hom)ᶜ, V.i.hom.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let U := V.X.openSub u
  let f : U ⟶ V.X := V.X.openImm u
  have rf : range f.hom = (range V.i.hom)ᶜ := Scheme.Opens.range_ι u
  have : ConnectedSpace (U.pt z) := by
    rw [(f.isEmbedding_an z).toHomeomorph.connectedSpace_iff,
      ← isConnected_iff_connectedSpace, f.range_an, rf]
    rw [V.i.range_an] at hc
    exact hc
  -- Resolve, isomorphically on U.
  obtain ⟨M,p,r⟩ := Resolution.resolve f.hom V.X.π inferInstance
  have := r.projective
  have := IsProjective.isProper p
  have : IsSFT p := {}
  have : IsSFT M.π := by rw [← r.over]; infer_instance
  let A : SchFT K := ⟨M.Y,M.π⟩
  let g : A ⟶ V.X := ⟨p,r.over⟩
  have : IsProper g.hom := ‹IsProper p›
  let j : U ⟶ A := ⟨M.j,M.over.trans f.over⟩
  have : IsOpenImmersion j.hom := M.openImm
  have conn : PathConnectedSpace (A.pt z) :=
    pathConnectedSpace_pt_of_snc M.snc j (fun x => (M.range x).mpr) z
  have exc : IsExcision V.i.hom g.hom :=
    (ResolutionInduction.excision f g j r.isPullback V.i (by rw [rf, compl_compl])).isExcision
  apply hp.of_subPull g (subPull_bijective_excision F z V.i g exc _ rfl _).injective
  intro B b _ rb
  refine qp_case jou hp hm _ M.quasiProjective conn M.snc ?_
  refine rb.trans ?_
  rw [show range V.i.hom = (range f.hom)ᶜ by rw [rf, compl_compl], preimage_compl]
  change (p ⁻¹' range f.hom)ᶜ = _
  rw [r.preimage]
  ext x
  simp only [mem_compl_iff, M.range, not_forall, not_not, mem_iUnion]
  rfl

end OAI.NumberTheory.Transcendence.TopAffine
