module

public import OAI.NumberTheory.Transcendence.PeriodSystems.CompatibleAdelicRealizations
public import OAI.NumberTheory.Transcendence.PeriodSystems.AnalyticBase
import OAI.NumberTheory.Transcendence.PeriodSystems.ProbeCoordinates
import OAI.NumberTheory.Transcendence.PeriodSystems.EtalePathAutomorphisms
import OAI.AlgebraicGeometry.EtaleOpenImmersions
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import Mathlib.LinearAlgebra.Countable

/-!
# Galois realization of étale loops at generic probe points

The injective evaluation on an affine chart identifies its étale paths
with paths induced by automorphisms of the complex field. Surjectivity
of path maps for open immersions transfers this result to the marked
base. A loop induces an automorphism fixing the entire evaluation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open _root_.AlgebraicGeometry CategoryTheory Groups Arch Site EtSite
open PeriodRelations.Adelic.Relative

private theorem exists_automorphism_of_genericEtalePath
    {k : Type} [Field k] [Countable k] {X : Scheme.{0}} [IrreducibleSpace X]
    (π : X ⟶ Sp k) [Smooth π] {A : Type} [CommRing A]
    (i : Sp A ⟶ X) [IsOpenImmersion i] (a b : (Sp A).pt ℂ)
    (ha : Function.Injective a.toRingHom) (hb : Function.Injective b.toRingHom)
    (p : EtPath (toGeomPt (i.pt a)) (toGeomPt (i.pt b))) :
    ∃ (σ : GalC) (h : Changes σ a b), (h.emb.push i).path = p := by
  let := (Sp.pre (i ≫ π)).toAlgebra
  have : Algebra.Smooth k A := by
    refine RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp
      (show Smooth (Sp.map (Sp.pre (i ≫ π))) from ?_))
    rw [Sp.map_pre]
    infer_instance
  have := Sp.countable_ring (i ≫ π)
  have := Shared.isIntegrallyClosed_of_smooth k A
  have : IsDomain A := ha.isDomain a.toRingHom
  obtain ⟨q, rfl⟩ := OAI.AlgebraicGeometry.EtalePath.surjective_map_of_openImmersion
    π i (toGeomPt a) (toGeomPt b) p
  obtain ⟨σ, h, rfl⟩ := exists_automorphism_of_etalePath a b ha hb q
  exact ⟨σ, h, (h.emb.sendPath_path i).symm⟩

/-- Every étale loop at the image of a generic probe point is induced by
an automorphism fixing the probe's coordinates. -/
theorem AffineProbe.exists_conjugateEmbedding_eq {W : MarkedBase}
    (P : AffineProbe W W.field) (c : P.IsChart) (v : P.LiftedPoint)
    (hv : W.Generic (P.lift v)) (w : MarkedEtalePath W (P.lift v) (P.lift v)) :
    ∃ (σ : GalC) (e : ∀ a, σ (P.eval v a) = P.eval v a), (P.conjugateEmbedding v v e).path = w := by
  let z := (P.point v).pt
  have hi : Function.Injective z.toRingHom := by
    rw [Sol.toRingHom_pt]
    exact (c.generic_iff_injective v).mp hv
  have := P.isChart_iff.mp c
  have := W.integral
  have : Countable W.field := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have lift {y : W.model.X.pt ℂ} (hy : y = P.f.pt z) (w : EtPath (toGeomPt y) (toGeomPt y)) :
      ∃ (σ : GalC) (_ : ∀ a, σ (P.eval v a) = P.eval v a)
        (g : EtEmbedding (toGeomPt y) (toGeomPt y)), g.hom = σ.toRingHom ∧ g.path = w := by
    subst y
    obtain ⟨σ, h, hg⟩ := exists_automorphism_of_genericEtalePath W.model.π P.f z z hi hi w
    refine ⟨σ, ?_, _, rfl, hg⟩
    have e : σ.toRingHom.comp z.toRingHom = z.toRingHom := h
    rw [Sol.toRingHom_pt] at e
    exact DFunLike.congr_fun e
  obtain ⟨σ, e, g, h, hg⟩ := lift (P.coveringPoint v) w
  exact ⟨σ, e, (congrArg EtEmbedding.path (EtEmbedding.ext h.symm)).trans hg⟩

end OAI.NumberTheory.Transcendence.PeriodSystems
