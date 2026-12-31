module

public import OAI.NumberTheory.Langlands.PPHom
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Hom

variable {C : Ac} {S T : RawPP C} (f : S.Hom T)
  {ι : Type*} (s : Finset ι) {X : C} (p : ι → S.pred X)

theorem app_finset_sup : f (s.sup p) = s.sup fun i => f (p i) := by
  classical
  induction s using Finset.induction_on <;> simp_all

theorem app_finset_inf : f (s.inf p) = s.inf fun i => f (p i) := by
  classical
  induction s using Finset.induction_on <;> simp_all

end OAI.NumberTheory.Langlands.RawPP.Hom
