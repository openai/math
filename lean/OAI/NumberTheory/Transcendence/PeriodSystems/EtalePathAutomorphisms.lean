module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.Density
import OAI.NumberTheory.Transcendence.PeriodRelations.GaloisSpecialization
import OAI.NumberTheory.Transcendence.Groups.Affine.Twist

/-!
# Galois realization of étale paths

Every étale path between generic complex points of a countable normal affine
scheme is induced by an automorphism of the complex numbers. Density of
Galois-induced paths and compactness of the image give the assertion.
-/

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open _root_.AlgebraicGeometry Groups Site PeriodRelations.Adelic.Relative
open PeriodRelations.Adelic.Relative.EtaleTransport

public lemma fixes_adjoin_of_comp_eq {ι : Type} {x : ι → ℂ} {σ : GalC}
    (h : σ ∘ x = x) : Fixes σ (IntermediateField.adjoin ℚ (Set.range x)) := by
  let K := IntermediateField.adjoin ℚ (Set.range x)
  have e : (Fixes.rat σ).algEquiv.toAlgHom.comp K.val = K.val :=
    IntermediateField.adjoin_algHom_ext ℚ (by rintro _ ⟨i,rfl⟩; exact congrFun h i)
  exact DFunLike.congr_fun e

variable {A : Type} [CommRing A] [Countable A] [IsDomain A] [IsIntegrallyClosed A]

lemma exists_automorphism_of_etaleLoop (x : Pt A) (hx : Function.Injective x.toRingHom) (p : Wire x x) :
    ∃ (σ : GalC) (h : Changes σ x x), h.wire = p := by
  let K := IntermediateField.adjoin ℚ (Set.range x.toRingHom)
  let φ := x.toRingHom.codRestrict K fun _ =>
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
  have e : (algebraMap K ℂ).comp φ = (Arch.toGeomPt x).rv := rfl
  have closed := (PeriodRelations.GaloisSpecialization.compact_galPath (y := Arch.toGeomPt x) e).isClosed
  obtain ⟨τ,rfl⟩ := closure_minimal (by
      rintro _ ⟨σ,h,rfl⟩
      have f : Fixes σ K := fixes_adjoin_of_comp_eq (funext (DFunLike.congr_fun h))
      exact ⟨Fixes.algEquiv f,rfl⟩)
    closed (dense_changes x x hx hx p)
  have h : Changes τ.toRingEquiv x x := RingHom.ext fun a => τ.commutes (φ a)
  exact ⟨_,h,rfl⟩

public theorem exists_automorphism_of_etalePath (x y : Pt A)
    (hx : Function.Injective x.toRingHom) (hy : Function.Injective y.toRingHom) (p : Wire x y) :
    ∃ (σ : GalC) (h : Changes σ x y), h.wire = p := by
  have : Nonempty (Wire x y) := ⟨p⟩
  obtain ⟨_,σ,g,_⟩ := (dense_changes x y hx hy).nonempty
  obtain ⟨τ,h,e⟩ := exists_automorphism_of_etaleLoop x hx (p.trans g.wire.symm)
  have i : Changes (τ.trans σ) x y :=
    (congrArg σ.toRingHom.comp h).trans g
  refine ⟨_,i,(h.emb.comp_path g.emb).trans ?_⟩
  change h.wire.trans g.wire = p
  rw [e,FPath.trans_assoc,FPath.symm_trans,FPath.trans_refl]

end OAI.NumberTheory.Transcendence.PeriodSystems
