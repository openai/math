module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
public import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rank of arrows and biproducts, tensor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open CategoryTheory.Langlands

open scoped Ac


section
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]

-- also OAI.CategoryTheory.Langlands.ProlongationTensor
private theorem rk_tensor {A B D E : C} (f : Mor A B) (g : Mor D E) :
    (len C).rk (f ⊗ₐ g) = (len C).rk f * (len C).rk g := by
  have ep : (f.factor ⊗ₐ g.factor).Epic := by
    rw [← wr_seq_wl]
    exact ((tRight_exact _).map_epic f.factor_epic).seq ((tLeft_exact _).map_epic g.factor_epic)
  have mn : (f.range.incl ⊗ₐ g.range.incl).Monic := by
    rw [← wr_seq_wl]
    exact ((tRight_exact _).map_monic f.range.incl_monic).seq
      ((tLeft_exact _).map_monic g.range.incl_monic)
  calc
    _ = (len C).rk (f.factor ⊗ₐ g.factor ≫ₐ f.range.incl ⊗ₐ g.range.incl) := by
      rw [tMap_seq_tMap, Mor.factor_incl, Mor.factor_incl]
    _ = _ := by
      rw [(len C).rk_epic_seq ep, (len C).rk_monic mn, len_tObj]; rfl

end

variable {C : Ac.{0}} [Tensor C] (S : Scope C) {X Y X' Y' : C}

lemma mass (X : C) : S.sys.mass X = len S.D (S.F X) := (len S.D).sb_top _

lemma mass_bip (X Y : C) : S.sys.mass (bip X Y) = S.sys.mass X + S.sys.mass Y := by
  rw [mass, mass, mass, (len S.D).iso (S.F.bipIso X Y), Length.bip]

lemma rank_full (f : S.A X Y)
    (h : S.rank f = S.sys.mass X) (k : S.rank f = S.sys.mass Y) :
    ∃ i : IsoA (S.i X) (S.i Y), i.hom = f := by
  rw [mass] at h k
  have hk : (S.val f).IsIso := (len_faithful S.D).isIso_iff.mpr ⟨h,k⟩
  obtain ⟨g,i,j⟩ := hk
  exact ⟨⟨f, g, i, j⟩, rfl⟩

lemma rank_tensor (f : S.A X X') (g : S.A Y Y') :
    S.rank (X := X ⊗ₒ Y) (Y := X' ⊗ₒ Y') (f ⊗ₐ g) = S.rank f * S.rank g := by
  unfold rank
  rw [S.val_tensor, ← rk_tensor, ← Length.rk_epic_seq _ (S.F.mul X Y).hom_epic,
    S.F.mul_tm, Length.rk_seq_monic _ _ (IsoA.hom_monic _)]


lemma rank_map (f : S.A X X') (g : S.A Y Y') :
    S.rank (X := bip X Y) (Y := bip X' Y') (bip.map f g) = S.rank f + S.rank g := by
  let v : AF S.cat S.D :=
    { obj := fun X => S.F X
      map := S.val
      map_seq := fun _ _ => rfl
      map_aid := fun _ => rfl
      map_add := fun _ _ => rfl }
  change (len _).rk (v.map (bip.map f g)) = (len _).rk (v.map f) + (len _).rk (v.map g)
  rw [← Length.rk_seq_monic _ _ (v.bipIso (S.i X') (S.i Y')).hom_monic, v.bipIso_natural,
    Length.rk_epic_seq _ (IsoA.hom_epic _), Length.rk_map]

theorem i_scalar (a : Mor (tUnit C) (tUnit C)) (X) :
    S.i.map (tScalar a X) = tScalar (C := S.cat) (S.i.map a) (S.i X) := by
  unfold tScalar
  rw [S.i.map_seq, S.i.map_seq, S.i_tensor, S.i.map_aid, ← S.i_left]
  rfl

theorem i_inl (X Y : C) :
    S.i.map (bip.inl (X := X) (Y := Y)) = (bip.inl : Mor (S.i X) (bip (S.i X) (S.i Y))) := by
  change S.F.map _ = S.ink.inl
  rw [S.match_]
  rfl

theorem i_inr (X Y : C) :
    S.i.map (bip.inr (X := X) (Y := Y)) = (bip.inr : Mor (S.i Y) (bip (S.i X) (S.i Y))) := by
  change S.F.map _ = S.ink.inr
  rw [S.match_]
  rfl

theorem i_fst (X Y : C) :
    S.i.map (bip.fst (X := X) (Y := Y)) = (bip.fst : Mor (bip (S.i X) (S.i Y)) (S.i X)) := by
  change S.F.map _ = S.ink.fst
  rw [S.match_]
  rfl

theorem i_snd (X Y : C) :
    S.i.map (bip.snd (X := X) (Y := Y)) = (bip.snd : Mor (bip (S.i X) (S.i Y)) (S.i Y)) := by
  change S.F.map _ = S.ink.snd
  rw [S.match_]
  rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
