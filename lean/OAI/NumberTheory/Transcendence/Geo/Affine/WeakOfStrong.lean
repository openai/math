module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Ambient
public import OAI.NumberTheory.Transcendence.Geo.An.AffineBundle
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.Topology

/-! # Weak Jouanolou from an affine bundle
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

def HasReplacement {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K) : Prop :=
  ∃ (A : SchFT K) (p : A ⟶ X) (σ : C(X.pt (Sp.pt s), A.pt (Sp.pt s))),
    Smooth p.hom ∧ IsAffine A.X ∧
    (PathConnectedSpace (X.pt (Sp.pt s)) → PathConnectedSpace (A.pt (Sp.pt s))) ∧
    ∀ x, p.an (Sp.pt s) (σ x) = x

lemma hasReplacement_of_bundle
    (h : ∀ {K : Type} [Field K] [CharZero K] (X : SchFT K)
      [IsQuasiProjective X.π],
      ∃ (A : Scheme) (p : A ⟶ X.X), IsAffine A ∧ p.LocallyAffineSpace) :
    ∀ {K : Type} [Field K] [CharZero K] (s : K →+* ℂ) (X : SchFT K)
      [IsQuasiProjective X.π], HasReplacement s X := by
  intro K _ _ s X _
  obtain ⟨A,p,aff,b⟩ := h X
  have := b.smooth
  have : IsSFT (p ≫ X.π) := {}
  let B : SchFT K := ⟨A,p ≫ X.π⟩
  let q : B ⟶ X := ⟨p,rfl⟩
  have soft : SoftMap (q.pt (s := Sp.pt s)) :=
    b.soft_pt.restrict (p := fun x => X.π.pt x = Sp.pt s)
      (q := fun y => (p ≫ X.π).pt y = Sp.pt s)
      (fun y => by rw [Scheme.pt.pt_comp])
  have := Geo.SASpace.metrizable Set.univ (X.pt (Sp.pt s))
  obtain ⟨σ,e⟩ := soft.section_exists
  exact ⟨B,q,σ,b.smooth,aff,fun _ => soft.pathConnectedSpace,e⟩

lemma WeakJouanolou.of_replacement
    (h : ∀ {K : Type} [Field K] [CharZero K] (s : K →+* ℂ) (X : SchFT K)
      [IsQuasiProjective X.π], HasReplacement s X) :
    WeakJouanolou := by
  intro K _ _ s X _ hc
  obtain ⟨_,_,_,a,b,c,d⟩ := h s X
  exact ⟨_,_,_,a,b,c hc,d⟩

theorem WeakJouanolou.of_bundle
    (h : ∀ {K : Type} [Field K] [CharZero K] (X : SchFT K)
      [IsQuasiProjective X.π],
      ∃ (A : Scheme) (p : A ⟶ X.X), IsAffine A ∧ p.LocallyAffineSpace) :
    WeakJouanolou :=
  WeakJouanolou.of_replacement (hasReplacement_of_bundle h)

end OAI.NumberTheory.Transcendence.TopAffine
