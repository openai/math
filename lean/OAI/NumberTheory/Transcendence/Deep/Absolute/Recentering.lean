module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.NQisoPass
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Recenter
public import OAI.NumberTheory.Transcendence.Deep.Et.GenHomotopy
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull

/-!
# Invariance by recentering

Criterion for an arrow of coefficients on valuation sites to induce
an isomorphism in cohomology after inverting p. For use with
the passage to the generic fiber.

The main argument works quite generally, for coherent sites and
a geometric morphism `f : T → S` provided with a retraction
`r` and a transformation from the identity to `f ∘ r`.

Assume the arrow (over f) is a rational quasi-isomorphism stalkwise
and that on the source coefficient sheaf the pullback by the
transformation, from that sheaf to its pullback by `f ∘ r`, is
itself a rational quasi-isomorphism. Then in cohomology the composite
of the arrow and r-pullback becomes a rational isomorphism (use
the transformation to verticalize). Now r-pullback is certainly
split mono, so the arrow is itself a rational isomorphism on cohomology.
-/

public section

namespace OAI.NumberTheory.Transcendence

universe u v w

variable {p : ℕ}

namespace CxSh.Arrow

variable {S : Site.{u}} {A B : CxSh.{u,w} S}

lemma nQiso_rg_id (h : CohCompactSite.{u,v,w} S)
    (a : A.BoundedBelow) (b : B.BoundedBelow)
    (u : A.Arrow B) (e : u.base = .id _) (hu : ∀ x, (u.app x).NQiso p) :
    u.rg.NQiso p := by
  rw [← u.arrow_vertical e] at hu ⊢
  rw [Hom.rg_arrow]
  exact h.nQiso a b hu

lemma nQiso_rg_of_trans (h : CohCompactSite.{u,v,w} S)
    (a : A.BoundedBelow) (b : B.BoundedBelow)
    (u : A.Arrow B) (hu : ∀ x, (u.app x).NQiso p)
    (g : Geom S S) (e : u.base = g)
    (τ : (Geom.id S).Trans g)
    (ht : ∀ x, ((τ.app x).actCx A).NQiso p) :
    u.rg.NQiso p := by
  subst g
  have key : (u.along τ).rg.NQiso p :=
    nQiso_rg_id h a b (u.along τ) rfl fun x => (hu x).comp (ht x)
  intro i
  rw [← along_rg_H u τ i]
  exact key i

variable {T : Site} {C : CxSh.{_,w} T}

lemma IsPull.inj_rg_of_retraction {C' : CxSh T} {u : C'.Arrow A} (hu : u.IsPull)
    (f : Geom T S) (e : u.base.comp f = .id T) (i : ℤ) :
    Function.Injective (u.rg.H i) := by
  have hf := congrArg (fun v => (rg v).H i) (hu.factor_comp (.id C') f e.symm)
  simp only [rg_comp, Cx.Hom.comp_H, rg_id, Cx.Hom.id_H] at hf
  exact (Function.LeftInverse.injective (fun x => DFunLike.congr_fun hf x))

lemma nQiso_rg_of_retraction (h : CohCompactSite.{u,v,w} S)
    (a : A.BoundedBelow) (c : C.BoundedBelow)
    (u : A.Arrow C) (hu : ∀ x, (u.app x).NQiso p)
    (r : Geom S T) (er : r.comp u.base = .id T)
    (g : Geom S S) (eg : u.base.comp r = g)
    (τ : (Geom.id S).Trans g)
    (ht : ∀ x, ((τ.app x).actCx A).NQiso p) :
    u.rg.NQiso p := by
  have cb : (r.pullCx C).BoundedBelow := c.imp (fun _ h x => h (r x))
  have hc := nQiso_rg_of_trans h a cb ((r.pullCxArrow C).comp u)
    (fun x => Cx.Hom.qiso_id.nQiso.comp (hu (r x))) g eg τ ht
  intro i
  specialize hc i
  rw [rg_comp, Cx.Hom.comp_H] at hc
  refine NIso.of_comp_inj (fun y hy => ⟨0, ?_⟩) hc
  simpa using (r.isPull_pullCxArrow C).inj_rg_of_retraction u.base er i (hy.trans (map_zero _).symm)

end CxSh.Arrow

namespace Deep.Recenter

open CategoryTheory AlgebraicGeometry ValSite

variable {X Y : PairScheme} {s : ValScale}
variable {A : CxSh.{_,w} (ValSite X)} {B : CxSh.{_,w} (ValSite Y)}

lemma nQiso_rg [X.right.IsSeparated]
    (r : Recenter X s Y) (f : Y ⟶ X)
    (h : r.left ≫ f.left = 𝟙 _) (h' : f.left ≫ r.left = 𝟙 _)
    (hs : ∀ y : ValPoint Y, y.idx.atScale s = y.idx.small)
    (hc : CohCompactSite.{_,v,w} (ValSite X))
    (a : A.BoundedBelow) (b : B.BoundedBelow)
    (u : A.Arrow B) (e : u.base = ValSite.map f)
    (hu : ∀ y, (u.app y).NQiso p)
    (ht : ∀ x : ValPoint X, ((x.widenGen s).actCx A).NQiso p) :
    u.rg.NQiso p :=
  u.nQiso_rg_of_retraction hc a b hu r.geom
    (by rw [e, r.geom_pre f h', widen_eq_id hs])
    (widen X s) (by rw [e, r.geom_post f h]) (widenTrans X s) ht

end Deep.Recenter
end OAI.NumberTheory.Transcendence
