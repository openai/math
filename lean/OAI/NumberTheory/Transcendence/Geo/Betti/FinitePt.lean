module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
import OAI.NumberTheory.Transcendence.Lefschetz.HSOps

/-! # Finite and base change for singular cohomology of SFT -/

public section

namespace OAI.NumberTheory.Transcendence.Betti

open AlgebraicGeometry Cell

variable {S : Scheme.{0}} [Cell.HBFinite] (R A : Type)
  [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing R]
  (X : SFT S) (s : S.pt ℂ) (i : ℤ)

lemma finite_pt : Module.Finite R (cohom R (X.pt s) i) :=
  Module.Finite.equiv
    (singleS (SFT.anFunctor s) R i X)

lemma isBaseChange_extendH_pt [Module.Flat R A] :
    IsBaseChange A (extendH R A (X.pt s) i) := by
  refine (IsBaseChange.iff_of_equiv_comm (singleS (SFT.anFunctor s) R i X)
    (singleS (SFT.anFunctor s) A i X) ?_).mp ((single X).isBaseChange_castB s i R A)
  exact LinearMap.ext fun x => (singleS_postS (SFT.anFunctor s) R
    (algebraMap R A).toAddMonoidHom x).symm

end OAI.NumberTheory.Transcendence.Betti
