module

public import OAI.NumberTheory.Transcendence.Lefschetz.An
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! # Analytic comparison across bases -/

@[expose] public section

noncomputable section

open CategoryTheory Topology

namespace AlgebraicGeometry.SFT

variable {S T : Scheme.{0}} (u : S ⟶ T) {s : S.pt ℂ} {t : T.pt ℂ}

variable {u} in
/-- A cartesian arrow gives a homeomorphism of analytic fibers. -/
def Cart.ptHomeo {X : SFT S} {Y : SFT T} (a : Cart u X Y) (h : u.pt s = t) :
    X.pt s ≃ₜ Y.pt t where
  toEquiv := a.ptEquiv' h
  continuous_toFun := by exact (a.pb.anHomeomorph h).continuous
  continuous_invFun := by exact (a.pb.anHomeomorph h).symm.continuous

variable {u} in
lemma Cart.ptHomeo_apply {X : SFT S} {Y : SFT T} (a : Cart u X Y) (h : u.pt s = t)
    (x : X.pt s) : a.ptHomeo h x = (a.pt x).cast h := rfl

/-- Comparison of fibers under base change. -/
def anBC (h : u.pt s = t) :
    baseChangeFunctor u ⋙ anFunctor s ⟶ anFunctor t where
  app X := TopCat.ofHom ⟨_, ((X.cart u).ptHomeo h).continuous⟩
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro x
    subst t
    exact baseChange_pt f u x

lemma anBC_app_apply (h : u.pt s = t) (X : SFT T) (x : (X.baseChange u).pt s) :
    (anBC u h).app X x = ((X.cart u).pt x).cast h := rfl

instance (h : u.pt s = t) : IsIso (anBC u h) := by
  have (X : SFT T) : IsIso ((anBC u h).app X) :=
    (TopCat.isIso_iff_isHomeomorph _).mpr ((X.cart u).ptHomeo h).isHomeomorph
  exact NatIso.isIso_of_isIso_app _

variable [IsSFT u]

/-- Inclusion of fibers under postcomposition. -/
def anToPost (h : u.pt s = t) :
    anFunctor s ⟶ postFunctor u ⋙ anFunctor t where
  app X :=
    let e (x : X.pt s) : (X.post u).π.pt x.val = t := by
      rw [post_π, Scheme.pt.pt_comp, x.property, h]
    TopCat.ofHom ⟨_, continuous_subtype_val.subtype_mk e⟩
  naturality _ _ _ := rfl

lemma anToPost_app_apply_val (h : u.pt s = t) (X : SFT S) (x : X.pt s) :
    (((anToPost u h).app X x : (X.post u).pt t)).val = x.val := rfl

end AlgebraicGeometry.SFT
