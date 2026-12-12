module

public import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionSpan
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
public import OAI.NumberTheory.Transcendence.Geo.SA.Topology
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.Affine.NeckScheme
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
import OAI.NumberTheory.Transcendence.Geo.Point.ClosedRep
import Mathlib.Analysis.Convex.Contractible

/-! # Proof of the suspension span property
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open Betti Set SFT Geo

variable {K : Type} [Field K]
  (s : (Sp K).pt ℂ) (F : Type) [Field F]
  {D X : SchFT K} {d : D ⟶ X}
  (S : Suspension d) {Y : Set X.X}

private lemma restriction [SATopology] (hc : IsClosed Y) (h : range d.hom ⊆ Y)
    (j : ℤ) :
    Function.Surjective (subPull F _ (S.mapsTo s (X.anSet s Y)) j) := by
  have sa : SA univ (fun x => x ∈ X.anSet s Y) :=
    (show SA univ (fun x : X.pt s => x.1) from SA.self.val).support_closed hc
  obtain ⟨_,le,op,_,e,he⟩ := SATopology.neighborhood sa
  exact subPull_surjective_of_open F ((fst X (Gm K)).an s)
    (prodPtHomeo _ _ s) (fun _ => rfl)
    (S.q.an s) (S.k.an s) (S.over s) (S.k.isOpenEmbedding_an s)
    (by
      rw [S.k.range_an]
      exact fun y => (S.cover y.1.support).imp_left fun hy => h hy)
    le e he op j

private lemma neck_prod [BettiExcision] [IsClosedImmersion d.hom]
    {B : Set X.X} (hb : IsClosed B) (hy : Y = range d.hom ∪ B) (G : SchFT K) :
    NeckExcision F
      ((fst X G).an s ⁻¹' X.anSet s Y) ((fst X G).an s ⁻¹' X.anSet s B)
      ((prodMap d (𝟙 G)).an s) := by
  rw [Hom.preimage_anSet, Hom.preimage_anSet]
  apply neckExcision_anSet F s _ (hb.preimage (fst X G).hom.continuous)
  rw [hy, range_hom_of_isPullback (isPullback_of_hom (isPullback_prodMap_id d G)),
    preimage_union]

theorem SuspensionSpan.assemblyStep : SATopology → BettiExcision → SuspensionSpan := by
  intro _ _ K _ _ s F _ D X d _ S B Y h hb hy j
  have hc : IsClosed Y := hy.symm ▸ d.hom.isClosedEmbedding.isClosed_range.union hb
  refine ⟨restriction s F S hc (by rw [hy]; exact subset_union_left) _, ?_⟩
  have : ContractibleSpace ((A1 K).pt s) := (A1.anHomeomorph s).contractibleSpace
  exact suspension_kernel F (anSet_mono s h)
    ((fst X (Gm K)).an s) (S.q.an s) (S.k.an s) (S.over s)
    _ _ (neckExcision_anSet F s d hb hy) (neck_prod s F hb hy (Gm K))
    ((prodMap (𝟙 D) (Gm.toA1 K)).an s) (S.v.an s) ((fst D (A1 K)).an s)
    (DFunLike.congr_fun (an_comm s S.vertical.symm))
    (DFunLike.congr_fun (an_comm s S.v_q))
    (prodPtHomeo _ _ s) (fun _ => rfl)

end OAI.NumberTheory.Transcendence.TopAffine
