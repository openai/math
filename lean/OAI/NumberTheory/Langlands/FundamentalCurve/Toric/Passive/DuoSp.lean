module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Passive.Duo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice

/-!
# Transport of specialization tests under padding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac

namespace Passive

variable {R : Arith}
local infixr:80 " ⋆ " => Bundle.tensor

private lemma fits_assoc (A B C : R.Bundle) :
    ((A ⋆ B) ⋆ C).Fits (A ⋆ B ⋆ C) (tAssoc ..) :=
  ⟨⟨_, A.map_tAssoc_hom B C⟩, _, A.map_tAssoc_inv B C⟩

private lemma fits_braid (A B : R.Bundle) :
    (A ⋆ B).Fits (B ⋆ A) (tBraid ..) :=
  ⟨⟨_, A.map_tBraid_hom B⟩, _, A.map_tBraid_inv B⟩

lemma fits_inter (A B C D : R.Bundle) :
    ((A ⋆ B) ⋆ C ⋆ D).Fits ((A ⋆ C) ⋆ B ⋆ D) (tInterchange ..) :=
  open Bundle.Fits in
  (fits_assoc ..).trans (((refl A).tensor
    ((fits_assoc B C D).symm.trans (((fits_braid ..).tensor (refl _)).trans
      (fits_assoc ..)))).trans (fits_assoc ..).symm)

lemma fits_three (P A B C : R.Bundle) :
    ((P ⋆ P ⋆ P) ⋆ A ⋆ B ⋆ C).Fits ((P ⋆ A) ⋆ (P ⋆ B) ⋆ (P ⋆ C)) (three ..) :=
  (fits_inter ..).trans ((Bundle.Fits.refl _).tensor (fits_inter ..))

variable {v : R.Place} [v.canSpec.Good] {t : ℝ}

lemma sp_le_imp {A B : R.Bundle} (P : R.Bundle)
    {e : IsoA (P ⋆ A).gen B.gen} (he : (P ⋆ A).Fits B e) {x y z : A.Cut}
    (h : sp v t A x ⊓ sp v t A y ≤ sp v t A z) :
    sp v t B (e.hom.push (.tensor ⊤ x)) ⊓ sp v t B (e.hom.push (.tensor ⊤ y)) ≤
      sp v t B (e.hom.push (.tensor ⊤ z)) := by
  have hm : ((v.reduce (-t) 0).map he.lift.hom).Monic :=
    ((v.reduce _ _).iso he.lift).hom_monic
  unfold sp at *
  rw [← he.map_lift_hom]
  simp only [← v.canSpec.push_sp_monic (-t) 0 (P ⋆ A) B hm,
    Specialization.sp_rgt, ← hm.push_inf, ← Place.rgt_inf]
  exact Mor.push_mono _ (v.rgt_mono _ _ P A h)

lemma duo_sp {A B : R.Bundle} (P : R.Bundle) {x y z : (A ⋆ B).Cut}
    (h : sp v t (A ⋆ B) x ⊓ sp v t (A ⋆ B) y ≤ sp v t (A ⋆ B) z) :
    let s := sp v t ((P ⋆ A) ⋆ (P ⋆ B))
    s (duo _ x) ⊓ s (duo _ y) ≤ s (duo _ z) :=
  sp_le_imp _ (fits_inter P P A B) h

lemma trio_sp {A B C : R.Bundle} (P : R.Bundle) {x y z : (A ⋆ B ⋆ C).Cut}
    (h : sp v t (A ⋆ B ⋆ C) x ⊓ sp v t (A ⋆ B ⋆ C) y ≤ sp v t (A ⋆ B ⋆ C) z) :
    let s := sp v t ((P ⋆ A) ⋆ (P ⋆ B) ⋆ (P ⋆ C))
    s (trio _ x) ⊓ s (trio _ y) ≤ s (trio _ z) :=
  sp_le_imp _ (fits_three P A B C) h

end Passive
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
