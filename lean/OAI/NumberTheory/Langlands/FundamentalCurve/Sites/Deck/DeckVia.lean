module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Deck

/-! Restrict the deck action along a homomorphism. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck

open CategoryTheory

variable {k : Type} [CommRing k] {D : Display k} {G H J : Type}
  [Group G] [Group H] [Group J] (S : Deck D G) (u : H →* G)

/-- Arrows after changing groups. -/
@[ext] structure Via (X Y : D.Test) where
  arr : S.Arr X Y
  tag : H
  eq : S.tag' arr = u tag

/-- Restrict deck action along a homomorphism. -/
def pre : Deck D H where
  Arr := S.Via u
  unit f := ⟨S.unit f, 1, (S.tag_unit' f).trans (map_one u).symm⟩
  comp f g := ⟨S.comp f.arr g.arr, g.tag * f.tag, by rw [S.tag_comp', f.eq, g.eq, map_mul]⟩
  id_comp f := Via.ext (S.id_comp f.arr) (mul_one _)
  comp_id f := Via.ext (S.comp_id f.arr) (one_mul _)
  assoc f g h := Via.ext (S.assoc ..) (mul_assoc ..).symm
  unit_comp f g := Via.ext (S.unit_comp ..) (one_mul _).symm
  proj f := S.proj f.arr
  proj_unit := S.proj_unit
  proj_comp _ _ := S.proj_comp ..
  tag' := Via.tag
  tag_unit' _ := rfl
  tag_comp' _ _ := rfl
  injective eq := S.injective (congrArg Via.arr eq)
  lift f e := by
    obtain ⟨g,hg⟩ := S.lift f.arr (by rw [f.eq, e, map_one])
    exact ⟨g,Via.ext hg e.symm⟩
  move h := S.move (u h)
  shift' h X := ⟨S.shift' (u h) X,h,S.tag_shift' ..⟩
  iso' h X := by
    obtain ⟨f,e,d⟩ := S.iso' (u h) X
    have eq := congrArg S.tag' e
    rw [S.tag_comp', S.tag_shift', S.tag_unit'] at eq
    exact ⟨⟨f,h⁻¹,by rw [map_inv]; exact eq_inv_of_mul_eq_one_left eq⟩,
      Via.ext e (inv_mul_cancel _), Via.ext d (mul_inv_cancel _)⟩
  tag_shift' _ _ := rfl
  proj_shift _ _ := S.proj_shift ..
  natural' h _ _ f := Via.ext (S.natural' (u h) f) ((mul_one _).trans (one_mul _).symm)

/-- Projection for a further restriction. -/
def viaMap {v : J →* G} (i : J →* H) (e : u.comp i = v) :
    DisplayMap (S.pre v).quot (S.pre u).quot where
  data X := X.data
  map' f := Via.mk f.arr (i f.tag) (f.eq.trans (DFunLike.congr_fun e.symm _))
  map_id' _ := Via.ext rfl (map_one i)
  map_comp' _ _ := Via.ext rfl (map_mul i _ _)
  base_map' _ := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck
