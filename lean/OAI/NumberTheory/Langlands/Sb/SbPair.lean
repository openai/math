module

public import OAI.CategoryTheory.Langlands.TensorScaling
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.IndepPair
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Cylinder independence

For subobjects of a measured tensor category, intersecting cylinders
in separate factors multiplies lengths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sb

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac} [Abel C] [Tensor C]

abbrev cyl {X : C} (U : Sb X) (Y : C) : Sb (X ⊗ₒ Y) := (tRight Y).sub U

variable [Measured C] [TensorMeasured C]

theorem rk_cyl_inf {X Y : C} (U : Sb X) (V : Sb Y) :
    rk ((tRight Y).sub U ⊓ (tLeft X).sub V) = rk U * rk V := by
  -- Compare the subobject meets via rank-nullity on U ⊗ Y → X ⊗ (Y/V);
  -- the map has another epi-mono factorization.
  have hex : (tRight Y).map U.incl ≫ₐ (tLeft X).map V.proj =
      (tLeft U.obj).map V.proj ≫ₐ (tRight V.quot).map U.incl := by
    change U.incl ▷ₐ Y ≫ₐ X ◁ₐ V.proj = U.obj ◁ₐ V.proj ≫ₐ U.incl ▷ₐ V.quot
    rw [← tMap_seq, ← tMap_seq]
    simp
  have e := (len C).rk_seq_add ((tRight Y).map U.incl) ((tLeft X).map V.proj)
  have hi (T : C) := (tRight_exact T).map_monic U.incl_monic
  rw [hex,
    (len C).rk_epic_seq ((tLeft_exact U.obj).map_epic V.proj_epic),
    (len C).rk_monic (hi _), (len C).rk_monic (hi _),
    ← (tLeft_exact X).sub_ker V.proj, V.ker_proj] at e
  change len C (U.obj ⊗ₒ V.quot) + rk ((tRight Y).sub U ⊓ (tLeft X).sub V) =
    len C (U.obj ⊗ₒ Y) at e
  rw [len_tObj, len_tObj] at e
  rw [(len C).add V.short, mul_add, add_comm (len C U.obj * len C V.obj)] at e
  exact add_left_cancel e

def pair (X Y : C) : IndepPair (Sb X) (Sb Y) (Sb (X ⊗ₒ Y)) where
  left :=
    { toFun := (tRight Y).sub
      map_inf' := (tRight_exact Y).sub_inf
      map_sup' := (tRight_exact Y).sub_sup
      map_top' := AF.sub_top _
      map_bot' := AF.sub_bot _ }
  right :=
    { toFun := (tLeft X).sub
      map_inf' := (tLeft_exact X).sub_inf
      map_sup' := (tLeft_exact X).sub_sup
      map_top' := AF.sub_top _
      map_bot' := AF.sub_bot _ }
  rk_inf := rk_cyl_inf

theorem pair_left {X : C} (Y : C) (U : Sb X) :
    (pair X Y).left U = (tRight Y).sub U := rfl

theorem pair_right (X : C) {Y : C} (V : Sb Y) :
    (pair X Y).right V = (tLeft X).sub V := rfl

end OAI.NumberTheory.Langlands.Sb

