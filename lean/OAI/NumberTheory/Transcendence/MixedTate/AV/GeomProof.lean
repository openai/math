module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomLocal
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Geom

/-!
# Proof of GeometryTheory
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {G H : AGp S} {G' : AGp T}

def GoodAffine (G : AGp S) : Prop := G.Good ∧ IsAffineHom G.alg.π

lemma GoodAffine.affine [IsAffine S] (h : G.GoodAffine) : IsAffine G.alg.X :=
  have := h.2
  isAffine_of_isAffineHom G.alg.π

lemma GoodAffine.of_cart (h : G'.GoodAffine) {u : S ⟶ T} (a : Cart u G G') :
    G.GoodAffine :=
  ⟨h.1.of_cart a, MorphismProperty.of_isPullback a.alg.pb h.2⟩

lemma GoodAffine.iso (h : G.GoodAffine) (e : G ≅ H) : H.GoodAffine :=
  h.of_cart (.ofIso e.symm)

lemma GoodAffine.prod (h : G.GoodAffine) (h' : H.GoodAffine) :
    (G.prod H).GoodAffine := by
  have hh := h.2
  have : IsAffineHom (Limits.pullback.fst G.alg.π H.alg.π) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.alg.π H.alg.π).flip h'.2
  exact ⟨h.1.prod h'.1, inferInstanceAs
    (IsAffineHom (Limits.pullback.fst G.alg.π H.alg.π ≫ G.alg.π))⟩

lemma goodAffine_trivial (S : Scheme.{0}) : (trivialGp S).GoodAffine :=
  ⟨(abVar_trivial S).toGood, inferInstanceAs (IsAffineHom (𝟙 S))⟩

lemma goodAffine_ga (R : Type) [CommRing R] : (GaGroup R).GoodAffine := by
  refine ⟨⟨inferInstanceAs (Smooth (A1 R).π), ⟨?_⟩⟩,
    inferInstanceAs (IsAffineHom (A1 R).π)⟩
  rw [geometrically_iff_of_isClosedUnderIsomorphisms]
  intro k _ u
  rw [← (gaCart u).alg.pb.isoPullback.hom.homeomorph.connectedSpace_iff]
  change ConnectedSpace (Sp (Polynomial k))
  infer_instance

lemma IsVector.goodAffine (h : G.IsVector) : G.GoodAffine := by
  obtain ⟨ι,_,c⟩ := h
  let a := (GaGroup _).cart S.toSpecΓ
  obtain ⟨A,⟨d⟩,hA⟩ := exists_VectorCoords_with S GoodAffine
    (goodAffine_trivial _) ((gaCoords _).back a)
    (fun _ h => h.prod ((goodAffine_ga _).of_cart a)) ι
  exact hA.iso (d.iso c.some)

lemma goodAffine_gm (R : Type) [CommRing R] : (GmGroup R).GoodAffine := by
  refine ⟨⟨inferInstanceAs (Smooth (Gm R).π), ⟨?_⟩⟩,
    inferInstanceAs (IsAffineHom (Gm R).π)⟩
  rw [geometrically_iff_of_isClosedUnderIsomorphisms]
  intro k _ u
  rw [← (gmCart u).alg.pb.isoPullback.hom.homeomorph.connectedSpace_iff]
  change ConnectedSpace (Sp (LaurentPolynomial k))
  infer_instance

lemma IsTorus.goodAffine (h : G.IsTorus) : G.GoodAffine := by
  obtain ⟨ι,_,c⟩ := h
  let a := (GmGroup _).cart S.toSpecΓ
  obtain ⟨A,⟨d⟩,hA⟩ := exists_TorusCoords_with S GoodAffine
    (goodAffine_trivial _) ((gmCoords _).back a)
    (fun _ h => h.prod ((goodAffine_gm _).of_cart a)) ι
  exact hA.iso (d.iso c.some)

theorem GeometryTheory.assemblyStep : GeometryTheory where
  good_extension h := h.total_good
  qp_extension h := h.total_qp
  vector h := ⟨h.goodAffine.1, h.goodAffine.affine⟩
  torus h := ⟨h.goodAffine.1, h.goodAffine.affine⟩

end OAI.NumberTheory.Transcendence.AGp
