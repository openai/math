module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Construct
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Base change of good groups, abelian varieties, extensions and 1-motives

Base change along any Cartesian arrow.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {G H K : AGp S} {G' H' K' : AGp T} {u : S ⟶ T}

lemma Good.of_cart (h : G'.Good) (a : Cart u G G') : G.Good where
  smooth := MorphismProperty.of_isPullback a.alg.pb h.smooth
  geo := MorphismProperty.of_isPullback a.alg.pb h.geo

lemma AbVar.of_cart (h : G'.AbVar) (a : Cart u G G') : G.AbVar where
  toGood := h.toGood.of_cart a
  projective := MorphismProperty.of_isPullback a.alg.pb h.projective

lemma Good.baseChange (h : G'.Good) (u : S ⟶ T) : (G'.baseChange u).Good :=
  h.of_cart (G'.cart u)

lemma Good.iso (h : G.Good) (e : G ≅ H) : H.Good :=
  h.of_cart (.ofIso e.symm)

lemma AbVar.baseChange (h : G'.AbVar) (u : S ⟶ T) : (G'.baseChange u).AbVar :=
  h.of_cart (G'.cart u)

lemma AbVar.iso (h : G.AbVar) (e : G ≅ H) : H.AbVar :=
  h.of_cart (.ofIso e.symm)

lemma Good.prod (h : G.Good) (h' : H.Good) : (G.prod H).Good := by
  obtain ⟨_,_⟩ := h
  obtain ⟨_,_⟩ := h'
  exact ⟨inferInstanceAs (Smooth (Limits.pullback.fst G.alg.π H.alg.π ≫ G.alg.π)),
    GeometricallyConnected.comp (Limits.pullback.fst G.alg.π H.alg.π) _⟩

lemma AbVar.prod (h : G.AbVar) (h' : H.AbVar) : (G.prod H).AbVar where
  toGood := h.toGood.prod h'.toGood
  projective := by
    have := h.projective
    have := h'.projective
    change IsProjective (Limits.pullback.fst G.alg.π H.alg.π ≫ G.alg.π)
    infer_instance

lemma Extension.of_cart {i : G ⟶ H} {p : H ⟶ K} {i' : G' ⟶ H'} {p' : H' ⟶ K'}
    (h : Extension i' p') {a : Cart u G G'} {b : Cart u H H'} {c : Cart u K K'}
    (hi : a.Comm b i i') (hp : b.Comm c p p') : Extension i p where
  inj s := fun _ _ e => (a.pt rfl).injective (h.inj _ (by rw [← hi.pt, ← hi.pt, e]))
  exact s x := by
    rw [← map_eq_zero_iff (c.pt rfl) (c.pt rfl).injective, hp.pt, h.exact]
    constructor
    · rintro ⟨y,e⟩
      exact ⟨(a.pt rfl).symm y, (b.pt rfl).injective (by simp [hi.pt, e])⟩
    · rintro ⟨y,rfl⟩
      exact ⟨a.pt rfl y, (hi.pt rfl y).symm⟩
  surj s y := by
    obtain ⟨x,hx⟩ := h.surj _ (c.pt rfl y)
    exact ⟨(b.pt rfl).symm x, (c.pt rfl).injective (by simp [hp.pt, hx])⟩

lemma Extension.baseChange {i : G' ⟶ H'} {p : H' ⟶ K'} (h : Extension i p) (u : S ⟶ T) :
    Extension (i.baseChange u) (p.baseChange u) :=
  h.of_cart (comm_baseChange i u) (comm_baseChange p u)

namespace SemiData

variable (d : G'.SemiData) (a : Cart u G G')

/-- Transport semiabelian data via a Cartesian arrow. -/
@[implicit_reducible] def back : G.SemiData where
  A := d.A.baseChange u
  T := d.T.baseChange u
  i := (d.T.cart u).liftMap a d.i
  p := a.liftMap (d.A.cart u) d.p
  av := d.av.baseChange u
  torus := d.torus.baseChange u
  seq := d.seq.of_cart (Cart.comm_liftMap ..) (Cart.comm_liftMap ..)

lemma comm_back_i : (d.T.cart u).Comm a (d.back a).i d.i :=
  Cart.comm_liftMap ..

lemma comm_back_p : a.Comm (d.A.cart u) (d.back a).p d.p :=
  Cart.comm_liftMap ..

/-- Base change of semiabelian data. -/
@[implicit_reducible] def baseChange (u : S ⟶ T) : (G'.baseChange u).SemiData where
  __ := d.back (G'.cart u)
  i := d.i.baseChange u
  p := d.p.baseChange u

lemma baseChange_i : (d.baseChange u).i = d.i.baseChange u := rfl

lemma baseChange_p : (d.baseChange u).p = d.p.baseChange u := rfl

end SemiData

lemma Semi.of_cart (h : G'.Semi) (a : Cart u G G') : G.Semi := by
  obtain ⟨d⟩ := h
  exact (d.back a).semi

lemma Semi.baseChange (h : G'.Semi) (u : S ⟶ T) : (G'.baseChange u).Semi :=
  h.of_cart (G'.cart u)

lemma Semi.iso (h : G.Semi) (e : G ≅ H) : H.Semi :=
  h.of_cart (.ofIso e.symm)

namespace VecExt

variable (E : G'.VecExt) (a : Cart u G G')

/-- Transport vector extension via a Cartesian arrow. -/
@[implicit_reducible] def back : G.VecExt where
  total := E.total.baseChange u
  ker := E.ker.baseChange u
  i := E.i.baseChange u
  p := (E.total.cart u).liftMap a E.p
  vector := E.vector.baseChange u
  seq := E.seq.of_cart (comm_baseChange ..) (Cart.comm_liftMap ..)

lemma back_i : (E.back a).i = E.i.baseChange u := rfl

lemma comm_back_p : (E.total.cart u).Comm a (E.back a).p E.p :=
  Cart.comm_liftMap ..

/-- Base change of vector extension. -/
@[implicit_reducible] def baseChange (u : S ⟶ T) : (G'.baseChange u).VecExt where
  __ := E.back (G'.cart u)
  p := E.p.baseChange u

lemma baseChange_i : (E.baseChange u).i = E.i.baseChange u := rfl

lemma baseChange_p : (E.baseChange u).p = E.p.baseChange u := rfl

end VecExt

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.OneMotive

variable {k K : Type} [Field k] [Field K] (M : OneMotive K) (u : Sp k ⟶ Sp K)

/-- Base change of 1-motive. -/
@[implicit_reducible] def baseChange : OneMotive k where
  G := M.G.baseChange u
  semi := M.semi.baseChange u
  r := M.r
  u := (M.G.cart u).liftRat.comp M.u

lemma baseChange_u (y : M.Y) : (M.baseChange u).u y = (M.G.cart u).liftRat (M.u y) := rfl

namespace VecExt

variable {M} (E : M.VecExt)

/-- Base change of vector extension. -/
@[implicit_reducible] def baseChange (u : Sp k ⟶ Sp K) : (M.baseChange u).VecExt where
  toVecExt := E.toVecExt.baseChange u
  u := (E.total.cart u).liftRat.comp E.u
  projects y := by
    change (E.p.baseChange u).pt _ ((E.total.cart u).liftRat _) = (M.G.cart u).liftRat _
    simp [E.projects]

lemma baseChange_i : (E.baseChange u).i = E.i.baseChange u := rfl

lemma baseChange_p : (E.baseChange u).p = E.p.baseChange u := rfl

lemma baseChange_u (y : M.Y) :
    (E.baseChange u).u y = (E.total.cart u).liftRat (E.u y) := rfl

end VecExt
end OAI.NumberTheory.Transcendence.OneMotive

/-! ## Also: products -/

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H K G' H' K' : AGp S}

lemma Extension.prod {i : G ⟶ H} {p : H ⟶ K} {i' : G' ⟶ H'} {p' : H' ⟶ K'}
    (h : Extension i p) (h' : Extension i' p') :
    Extension (prodMap i i') (prodMap p p') where
  inj s := by
    intro x y e
    have eq := congrArg (prodPtEquiv _ _ s) e
    simp at eq
    exact prod_pt_ext (h.inj _ eq.1) (h'.inj _ eq.2)
  exact s x := by
    constructor
    · intro e
      have eq := congrArg (prodPtEquiv _ _ s) e
      simp at eq
      obtain ⟨y,ey⟩ := (h.exact _ _).mp eq.1
      obtain ⟨z,ez⟩ := (h'.exact _ _).mp eq.2
      exact ⟨pairPt y z, by simp [ey, ez]⟩
    · rintro ⟨y,rfl⟩; simp [h.zero_pt, h'.zero_pt]
  surj s x := by
    obtain ⟨y,ey⟩ := h.surj s ((fst _ _).pt _ x)
    obtain ⟨z,ez⟩ := h'.surj s ((snd _ _).pt _ x)
    exact ⟨pairPt y z, by simp [ey, ez]⟩

@[implicit_reducible] def SemiData.prod (d : G.SemiData) (e : H.SemiData) :
    (G.prod H).SemiData where
  A := d.A.prod e.A
  T := d.T.prod e.T
  i := prodMap d.i e.i
  p := prodMap d.p e.p
  av := d.av.prod e.av
  torus := d.torus.prod e.torus
  seq := d.seq.prod e.seq

lemma Semi.prod (h : G.Semi) (h' : H.Semi) : (G.prod H).Semi := by
  obtain ⟨d⟩ := h; obtain ⟨e⟩ := h'
  exact (d.prod e).semi

@[implicit_reducible] def VecExt.prod (E : G.VecExt) (F : H.VecExt) :
    (G.prod H).VecExt where
  total := E.total.prod F.total
  ker := E.ker.prod F.ker
  i := prodMap E.i F.i
  p := prodMap E.p F.p
  vector := E.vector.prod F.vector
  seq := E.seq.prod F.seq

end OAI.NumberTheory.Transcendence.AGp
