module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Geom
public import OAI.NumberTheory.Transcendence.MixedTate.AV.HomSmooth
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Rational
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.Transcendence.Geo.Smooth.Shrink
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Division covers

Over a field, étale homomorphisms with geometrically connected target
are finite and surjective. Indeed, surjectivity is a consequence of
openness and connectedness, and properness descends from pulling back
the map along itself.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry

lemma etale_to_locallyQuasiFinite {X Y : Scheme} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  exact top_unique fun x _ => (f.etaleAt x).quasiFiniteAt

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

lemma torsor_pb {S : Scheme.{0}} {G H K : AGp S} {i : K ⟶ G} {f : G ⟶ H}
    {z : K ⟶ trivialGp S} (h : IsPullback i z f 0) :
    IsPullback (fst G K) (fst G K + (snd G K ≫ i)) f f := by
  have hi : i ≫ f = 0 := by rw [h.w, comp_zero]
  refine PtPullback.isPullback ⟨?_,?_,?_⟩
  · simp [Preadditive.add_comp, Category.assoc, hi]
  · intro R _ s a b h1 h2
    simp [h1] at h2
    have h2 := (ptPullback h).ext h2 (Subsingleton.elim ..)
    rw [← pairPt_fst_snd a, h1, h2, pairPt_fst_snd]
  · intro R _ s x y e
    obtain ⟨a,ha,-⟩ := (ptPullback h).surj (y-x) 0 (by simp [e])
    exact ⟨pairPt x a, by simp, by simp [ha]⟩

namespace Hom

variable {k : Type} [Field k] {G H : AGp (Sp k)}

lemma finite_of_quasiFinite (f : G ⟶ H) [Flat f.alg.hom] [Surjective f.alg.hom]
    [LocallyQuasiFinite f.alg.hom] : IsFinite f.alg.hom := by
  let zero : trivialGp (Sp k) ⟶ H := 0
  let K := pullback f zero
  let z := pullback.snd f zero
  have hp := IsPullback.of_hasPullback f zero
  have : LocallyQuasiFinite K.alg.π := by
    have h : LocallyQuasiFinite z.alg.hom :=
      MorphismProperty.of_isPullback (SFT.isPullback_hom (isPullback_alg hp)) (by infer_instance)
    have e : z.alg.hom = K.alg.π := (Category.comp_id _).symm.trans z.alg.over
    rwa [e] at h
  have := IsFinite.of_locallyQuasiFinite K.alg.π
  have h₁ : UniversallyClosed (fst G K).alg.hom := by
    rw [fst_alg]
    exact MorphismProperty.of_isPullback (SFT.prod_pb ..).flip (by infer_instance)
  have : UniversallyClosed f.alg.hom :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (SFT.isPullback_hom (isPullback_alg (torsor_pb hp)))
      ⟨⟨by infer_instance, by infer_instance⟩, by infer_instance⟩ h₁
  have : IsProper f.alg.hom := {}
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

lemma finite_of_etale (f : G ⟶ H) [GeometricallyConnected H.alg.π] [Etale f.alg.hom] :
    IsFinite f.alg.hom := by
  have := etale_to_locallyQuasiFinite f.alg.hom
  have := f.surjective_of_open
  exact f.finite_of_quasiFinite

end Hom

lemma Good.isogeny {k : Type} [Field k] {G H : AGp (Sp k)} (hG : G.Good) (hH : H.Good)
    (f : G ⟶ H) {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
    (hd : Function.Bijective (f.d s)) :
    IsFinite f.alg.hom ∧ Etale f.alg.hom ∧ Surjective f.alg.hom := by
  obtain ⟨_,_⟩ := hG
  obtain ⟨_,_⟩ := hH
  have he := (f.etale_iff _).mpr hd
  exact ⟨f.finite_of_etale, he, f.surjective_of_open⟩

lemma Good.division {k : Type} [Field k] {G : AGp (Sp k)} (hG : G.Good)
    {n : ℕ} (hn : (n : k) ≠ 0) :
    IsFinite (n : G.End).alg.hom ∧ Etale (n : G.End).alg.hom ∧
      Surjective (n : G.End).alg.hom := by
  apply hG.isogeny hG _ (s := Sp.pt (.id k))
  simpa [← Nat.cast_smul_eq_nsmul k] using!
    (LinearEquiv.smulOfNeZero k G.ratLie (n : k) hn).bijective

theorem DivisionTheory.assemblyStep : DivisionTheory where
  finite_etale h _ hn := h.division (Nat.cast_ne_zero.mpr hn.ne')

end OAI.NumberTheory.Transcendence.AGp
