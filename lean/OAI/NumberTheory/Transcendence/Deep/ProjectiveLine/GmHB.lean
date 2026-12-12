module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmBetti
public import OAI.NumberTheory.Transcendence.Lefschetz.HSOps
public import OAI.NumberTheory.Transcendence.Lefschetz.HB

/-! The positive loop basis on the multiplicative group. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Cell Module

namespace AlgebraicGeometry.Gm

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
variable (s : (Sp k).pt ℂ)

/-- Evaluation on the positive loop. -/
def hbEquiv (R : Type) [CommRing R] :
    (single (Gm k)).HB s R 1 ≃ₗ[R] R :=
  (singleS (SFT.anFunctor s) R 1 (Gm k)).trans
    { bettiEquiv s with map_smul' := fun _ _ => bettiEquiv_smul _ _ }

lemma hbEquiv_apply (a : (single (Gm k)).HB s R 1) :
    hbEquiv s R a = bettiEquiv s (singleS (SFT.anFunctor s) R 1 _ a) := rfl

lemma hbEquiv_post (f : R →+ S) (a : (single (Gm k)).HB s R 1) :
    hbEquiv s S ((single (Gm k)).postS (SFT.anFunctor s) 1 f a) = f (hbEquiv s R a) := by
  rw [hbEquiv_apply, singleS_postS]
  exact bettiEquiv_post _ _

/-- Basis dual to the positive loop. -/
def hbBasis (R : Type) [CommRing R] :
    Basis Unit R ((single (Gm k)).HB s R 1) :=
  (Basis.singleton Unit R).map (hbEquiv s R).symm

lemma hbBasis_apply (i : Unit) :
    hbBasis s R i = (hbEquiv s R).symm 1 := by
  rw [hbBasis, Basis.map_apply, Basis.singleton_apply]

@[simp] lemma hbEquiv_hbBasis (i : Unit) :
    hbEquiv s R (hbBasis s R i) = 1 := by
  rw [hbBasis_apply, LinearEquiv.apply_symm_apply]

lemma hbBasis_repr (a : (single (Gm k)).HB s R 1) (i : Unit) :
    (hbBasis s R).repr a i = hbEquiv s R a := by
  rw [hbBasis, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Basis.singleton_repr]

lemma post_hbBasis (f : R →+* S) (i : Unit) :
    (single (Gm k)).postS (SFT.anFunctor s) 1 f.toAddMonoidHom (hbBasis s R i) =
      hbBasis s S i := by
  apply (hbEquiv s S).injective
  rw [hbEquiv_post, hbEquiv_hbBasis, hbEquiv_hbBasis]
  exact map_one f

end AlgebraicGeometry.Gm
