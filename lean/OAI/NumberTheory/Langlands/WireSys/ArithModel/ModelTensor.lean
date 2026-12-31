module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ResolutionModel
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-!
# Arrows and cylinders in arithmetic models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} (M : S.ArithModel) {X Y : C}

abbrev mapObj (f : Mor X Y) : Mor (M.bundle X).obj (M.bundle Y).obj := M.F.map f

def mapGen (f : Mor X Y) : Mor (M.bundle X).gen (M.bundle Y).gen :=
  (M.bundle X).map (M.bundle Y) (M.mapObj f)

def mulObj (X Y : C) :
    IsoA ((M.bundle X).tensor (M.bundle Y)).obj (M.bundle (X ⊗ₒ Y)).obj :=
  M.R.obj.iso (M.F.mul X Y)

def mulGen (X Y : C) :
    IsoA ((M.bundle X).tensor (M.bundle Y)).gen (M.bundle (X ⊗ₒ Y)).gen :=
  ((M.bundle X).tensor (M.bundle Y)).mapIso (M.bundle _) (M.mulObj X Y)

theorem cut_map (f : Mor X Y) (p : S.pred X) :
    M.cut (S.map f p) = (M.mapGen f).push (M.cut p) :=
  M.emb.app_map f p

theorem cut_pre (f : Mor X Y) (q : S.pred Y) :
    M.cut (S.pre f q) = (M.mapGen f).pull (M.cut q) :=
  M.emb.app_pre f q

theorem cut_rect (p : S.pred X) (q : S.pred Y) :
    M.cut (S.ten.rect p q) = (M.mulGen X Y).hom.push ((M.cut p).tensor (M.cut q)) := by
  refine (M.emb.app_rect p q).trans ?_
  refine (pull_rect (ofCategory M.R.G) (M.F.seq M.R.genT) (M.emb p) (M.emb q)).trans ?_
  change (aid _ ≫ₐ (M.mulGen X Y).hom).push
      ((TensorPP.ofCategory M.R.G).rect (M.cut p) (M.cut q)) = _
  rw [Mor.aid_seq, TensorPP.ofCategory_rect]

theorem cut_cyl (p : S.pred X) (Y : C) :
    M.cut (S.ten.cyl Y p) = (M.mulGen X Y).hom.push ((M.cut p).tensor ⊤) := by
  rw [← S.ten.rect_top, cut_rect,
    show M.cut (⊤ : S.pred Y) = ⊤ from M.emb.app_top]

theorem cut_lcyl (X : C) (q : S.pred Y) :
    M.cut (S.ten.lcyl X q) =
      (M.mulGen X Y).hom.push ((⊤ : (M.bundle X).Cut).tensor (M.cut q)) := by
  rw [← S.ten.top_rect, cut_rect,
    show M.cut (⊤ : S.pred X) = ⊤ from M.emb.app_top]

def isoObj (e : IsoA X Y) : IsoA (M.bundle X).obj (M.bundle Y).obj :=
  M.R.obj.iso (M.F.iso e)

@[simp] theorem isoObj_hom (e : IsoA X Y) : (M.isoObj e).hom = M.mapObj e.hom := rfl
@[simp] theorem isoObj_inv (e : IsoA X Y) : (M.isoObj e).inv = M.mapObj e.inv := rfl

theorem mapObj_aid (X : C) : M.mapObj (aid X) = aid _ := M.F.map_aid X

theorem mapObj_seq {Z : C} (f : Mor X Y) (g : Mor Y Z) :
    M.mapObj (f ≫ₐ g) = M.mapObj f ≫ₐ M.mapObj g := M.F.map_seq f g

theorem mulObj_nat {X' Y' : C} (f : Mor X X') (g : Mor Y Y') :
    M.mapObj f ⊗ₐ M.mapObj g ≫ₐ (M.mulObj X' Y').hom =
      (M.mulObj X Y).hom ≫ₐ M.mapObj (f ⊗ₐ g) :=
  M.F.mul_nat f g

theorem mulObj_assoc (X Y Z : C) :
    (M.mulObj X Y).hom ▷ₐ (M.bundle Z).obj ≫ₐ (M.mulObj (X ⊗ₒ Y) Z).hom ≫ₐ
        M.mapObj (tAssoc X Y Z).hom =
      (tAssoc (M.bundle X).obj (M.bundle Y).obj (M.bundle Z).obj).hom ≫ₐ
        (M.bundle X).obj ◁ₐ (M.mulObj Y Z).hom ≫ₐ (M.mulObj X (Y ⊗ₒ Z)).hom :=
  M.F.assoc X Y Z

end OAI.NumberTheory.Langlands.WireSys.ArithModel
