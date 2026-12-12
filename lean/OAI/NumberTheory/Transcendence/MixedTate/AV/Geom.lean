module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Construct

/-!
# Geometric inputs

Basic geometry of extensions of algebraic groups and of division covers.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

class GeometryTheory : Prop where
  good_extension {k : Type} [Field k] {G H K : AGp (Sp k)} {i : G ⟶ H} {p : H ⟶ K}
    (h : Extension i p) (hG : G.Good) (hK : K.Good) : H.Good
  qp_extension {k : Type} [Field k] {G H K : AGp (Sp k)} {i : G ⟶ H} {p : H ⟶ K}
    (h : Extension i p) (hG : IsAffine G.alg.X) (hK : IsQuasiProjective K.alg.π) :
    IsQuasiProjective H.alg.π
  vector {k : Type} [Field k] {G : AGp (Sp k)} (h : G.IsVector) :
    G.Good ∧ IsAffine G.alg.X
  torus {k : Type} [Field k] {G : AGp (Sp k)} (h : G.IsTorus) :
    G.Good ∧ IsAffine G.alg.X

class DivisionTheory : Prop where
  finite_etale {k : Type} [Field k] [CharZero k] {G : AGp (Sp k)}
    (h : G.Good) {n : ℕ} (hn : 0 < n) :
    IsFinite (n : G.End).alg.hom ∧ Etale (n : G.End).alg.hom ∧
      Surjective (n : G.End).alg.hom

variable {k : Type} [Field k] {G H K : AGp (Sp k)} {i : G ⟶ H} {p : H ⟶ K}

lemma Good.finite_etale [DivisionTheory] [CharZero k] (h : G.Good) {n : ℕ} (hn : 0 < n) :
    IsFinite (n : G.End).alg.hom ∧ Etale (n : G.End).alg.hom ∧
      Surjective (n : G.End).alg.hom :=
  DivisionTheory.finite_etale h hn

lemma AbVar.qp (h : G.AbVar) : IsQuasiProjective G.alg.π :=
  have := h.projective; IsProjective.isQuasiProjective _

variable [GeometryTheory]

lemma Extension.good (h : Extension i p) (hG : G.Good) (hK : K.Good) : H.Good :=
  GeometryTheory.good_extension h hG hK

lemma Extension.qp (h : Extension i p) (hG : IsAffine G.alg.X)
    (hK : IsQuasiProjective K.alg.π) : IsQuasiProjective H.alg.π :=
  GeometryTheory.qp_extension h hG hK

lemma IsVector.good (h : G.IsVector) : G.Good := (GeometryTheory.vector h).1
lemma IsTorus.good (h : G.IsTorus) : G.Good := (GeometryTheory.torus h).1

lemma IsVector.affine (h : G.IsVector) : IsAffine G.alg.X := (GeometryTheory.vector h).2
lemma IsTorus.affine (h : G.IsTorus) : IsAffine G.alg.X := (GeometryTheory.torus h).2

lemma SemiData.good (d : G.SemiData) : G.Good :=
  d.seq.good d.torus.good d.av.toGood

lemma SemiData.qp (d : G.SemiData) : IsQuasiProjective G.alg.π :=
  d.seq.qp d.torus.affine d.av.qp

lemma Semi.good (h : G.Semi) : G.Good := by obtain ⟨d⟩ := h; exact d.good

lemma Semi.qp (h : G.Semi) : IsQuasiProjective G.alg.π := by obtain ⟨d⟩ := h; exact d.qp

lemma VecExt.good (E : G.VecExt) (h : G.Good) : E.total.Good :=
  E.seq.good E.vector.good h

lemma VecExt.qp (E : G.VecExt) (h : IsQuasiProjective G.alg.π) :
    IsQuasiProjective E.total.alg.π :=
  E.seq.qp E.vector.affine h

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.OneMotive

variable [AGp.GeometryTheory] {k : Type} [Field k] {M : OneMotive k}

lemma VecExt.good (E : M.VecExt) : E.total.Good := E.toVecExt.good M.semi.good

lemma VecExt.qp (E : M.VecExt) : IsQuasiProjective E.total.alg.π := E.toVecExt.qp M.semi.qp

end OAI.NumberTheory.Transcendence.OneMotive
