module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.TensorPP.OfCategory
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.OfCategoryRank

/-!
# Generic cuts as a wire system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open CategoryTheory.Langlands

open scoped Ac

variable (C : Ac) [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

/-- The wire system of a tensor-measured category. -/
@[instance_reducible] def ofCategory : WireSys C where
  toRankPP := RankPP.ofCategory C
  ten := TensorPP.ofCategory C
  len_unit := ((len C).sb_top _).trans (len_tUnit C)
  len_cyl Y X p := by
    change Sb X at p
    change (len C).rk ((tRight Y).map p.incl) =
      len C p.obj * (len C).sb (⊤ : Sb Y)
    rw [(len C).rk_monic ((tRight_exact Y).map_monic p.incl_monic),
      Length.sb_top]
    exact len_tObj p.obj Y

@[simp] theorem mass_ofCategory (X : C) : (ofCategory C).mass X = len C X :=
  (len C).sb_top X

end OAI.NumberTheory.Langlands.WireSys
