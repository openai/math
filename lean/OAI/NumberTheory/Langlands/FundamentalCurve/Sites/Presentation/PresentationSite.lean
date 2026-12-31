module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cartesian

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


variable {k : Type} [CommRing k] {D E : Display k}

namespace Presentation

variable (P : Presentation D) {X Y : P.site.Test}

theorem cartesian_iff (f : X ⟶ Y) :
    Cartesian f ↔ Cartesian (P.proj.map f) := by
  constructor
  · intro hf Z g p h
    let A := P.test Z (P.map g (P.label Y))
    let g' : A ⟶ Y := P.arr g (P.matches_map ..)
    obtain ⟨a, ⟨ha, ha'⟩, u⟩ := hf g' p h
    refine ⟨P.proj.map a, ⟨?_, ha'⟩, ?_⟩
    · rw [← DisplayMap.map_comp, ha]
      rfl
    · rintro b ⟨hb, hb'⟩
      let b' : A ⟶ X := P.arr b (by
        apply (P.matches_comp_iff (P.proj_matches f) _ _).mp
        simpa only [hb] using P.matches_map g (P.label Y))
      have e : b' = a := u _ ⟨P.hom_ext hb, hb'⟩
      rw [← e]
      rfl
  · intro hf Z g p h
    obtain ⟨a, ⟨ha, ha'⟩, u⟩ := hf (P.proj.map g) p h
    let a' : Z ⟶ X := P.arr a (by
      apply (P.matches_comp_iff (P.proj_matches f) _ _).mp
      rw [ha]
      exact P.proj_matches g)
    refine ⟨a', ⟨P.hom_ext ha, ha'⟩, ?_⟩
    rintro b ⟨hb, hb'⟩
    exact P.hom_ext (u _ ⟨by rw [← DisplayMap.map_comp, hb], hb'⟩)

theorem hasLift (Y : P.site.Test) {S} {p : S ⟶ Y.base}
    (h : HasLift (P.proj.obj Y) p) : HasLift Y p := by
  obtain ⟨x, f, hf, hf'⟩ := h
  exact ⟨(P.test ⟨S, x⟩ (P.map f (P.label Y))).data, P.arr f (P.matches_map ..),
    (P.cartesian_iff _).mpr hf, hf'⟩

instance [IsSite D] : IsSite P.site where
  hasLift Y _ p hp := P.hasLift Y (IsSite.hasLift (P.proj.obj Y) p hp)

instance [IsPrest D] : IsPrest P.site where
  cartesian _ := (P.cartesian_iff _).mpr (IsPrest.cartesian _)
  hasLift Y _ p := P.hasLift Y (IsPrest.hasLift (P.proj.obj Y) p)

instance : IsSiteMap P.proj where
  cartesian _ hf := (P.cartesian_iff _).mp hf

instance (F : DisplayMap E D) [IsSiteMap F] (l h) : IsSiteMap (P.lift F l h) where
  cartesian hp hf := (P.cartesian_iff _).mpr (F.cartesian hf hp)

end Presentation

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
