module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelTensor
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverTensor
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-!
# Decoding a pair
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open scoped Ac


open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} (M : S.ArithModel) {X Y : C}

/-- Model embedding over generic wires. -/
abbrev genEmb : S.EmbOver (M.F.seq M.R.genT) M.R.wireSys :=
  M.emb.asOver

/-- Reading on the tensor of the decoded bundles. -/
def pair (X Y : C) :
    RankHom (S.pred (X ⊗ₒ Y)) ((M.bundle X).tensor (M.bundle Y)).Cut :=
  M.genEmb.pair X Y

@[simp] theorem pair_scale (X Y : C) : (M.pair X Y).scale = 1 :=
  M.genEmb.pair_scale

theorem pair_pull (p : S.pred (X ⊗ₒ Y)) :
    M.pair X Y p = ((M.F.seq M.R.genT).mul X Y).hom.pull (M.cut p) :=
  ((M.F.seq M.R.genT).mul X Y).symm.push_eq_pull _

theorem pair_cyl (Y : C) (p : S.pred X) :
    M.pair X Y (S.ten.cyl Y p) = (tRight (M.bundle Y).gen).sub (M.cut p) :=
  M.genEmb.pair_cyl Y p

theorem pair_lcyl (X : C) (p : S.pred Y) :
    M.pair X Y (S.ten.lcyl X p) = (tLeft (M.bundle X).gen).sub (M.cut p) :=
  (M.genEmb.pair_lcyl X p).trans (TensorPP.ofCategory_lcyl ..)

theorem pair_boxPlus (p : S.pred X) (q : S.pred Y) :
    M.pair X Y (S.ten.cyl Y p ⊔ S.ten.lcyl X q) = (M.cut p).boxPlus (M.cut q) := by
  rw [map_sup, pair_cyl, pair_lcyl]
  rfl

theorem mulGen_eq (X Y : C) :
    (M.F.seq M.R.genT).mul X Y = M.mulGen X Y :=
  IsoA.ext (Mor.aid_seq (M.mulGen X Y).hom)

theorem pair_pre_left {X' : C} (f : Mor X X') (p : S.pred (X' ⊗ₒ Y)) :
    M.pair X Y (S.pre (f ▷ₐ Y) p) =
      (M.mapGen f ▷ₐ (M.bundle Y).gen).pull (M.pair X' Y p) := by
  have := M.genEmb.pair_pre f (aid Y) p
  rw [(M.F.seq M.R.genT).map_aid] at this
  exact this

theorem pair_pre_right {Y' : C} (f : Mor Y Y') (p : S.pred (X ⊗ₒ Y')) :
    M.pair X Y (S.pre (X ◁ₐ f) p) =
      ((M.bundle X).gen ◁ₐ M.mapGen f).pull (M.pair X Y' p) := by
  have := M.genEmb.pair_pre (aid X) f p
  rw [(M.F.seq M.R.genT).map_aid] at this
  exact this

end OAI.NumberTheory.Langlands.WireSys.ArithModel
