module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.AffSquare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cartesian

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

open Limits

variable {k : Type} [CommRing k] {D E : Display k} {P X Y Z : D.Test}

/-- Vertical cartesian arrow over a flat affine map. -/
structure VFlat (f : X ⟶ Y) : Prop where
  cartesian : Cartesian f
  flat : IsFlatMap (baseMap f)

@[simp] theorem VFlat.id (X : D.Test) : VFlat (𝟙 X) := ⟨by simp, by simp⟩

theorem VFlat.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : VFlat f) (hg : VFlat g) :
    VFlat (f ≫ g) :=
  ⟨hf.cartesian.comp hg.cartesian, by rw [baseMap_comp]; exact hf.flat.comp hg.flat⟩

theorem VFlat.map {f : X ⟶ Y} (hf : VFlat f) (F : DisplayMap D E) [IsSiteMap F] :
    VFlat (F.map f) :=
  ⟨F.cartesian hf.cartesian hf.flat, by rw [F.base_map]; exact hf.flat⟩

variable {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

theorem isPullback_cartesian (hg : Cartesian g) (hp : Cartesian p)
    (w : p ≫ f = q ≫ g)
    (h : IsPullback (baseMap p) (baseMap q) (baseMap f) (baseMap g)) :
    IsPullback p q f g := by
  refine .mk' w ?_ ?_
  · intro T a b e e'
    exact hp.ext (h.hom_ext (by simp only [← baseMap_comp, e])
      (by simp only [← baseMap_comp, e'])) e
  · intro T a b e
    obtain ⟨i, e₁, e₂⟩ := h.exists_lift (baseMap a) (baseMap b) (by
      simp only [← baseMap_comp, e])
    obtain ⟨l, hl, hl'⟩ := hp.exists_lift a i e₁.symm
    refine ⟨l, hl, hg.ext ?_ ?_⟩
    · rw [baseMap_comp, hl', e₂]
    · rw [Category.assoc, ← w, ← Category.assoc, hl, e]

namespace VFlat
variable [IsSite D]

theorem exists_square (hg : VFlat g) (f : X ⟶ Z) :
    ∃ (P : D.Test) (p : P ⟶ X) (q : P ⟶ Y), Cartesian p ∧ IsPullback p q f g ∧
      IsPullback (baseMap p) (baseMap q) (baseMap f) (baseMap g) := by
  have h := IsPullback.of_hasPullback (baseMap f) (baseMap g)
  let l := Lift.ofFlat X _ (hg.flat.baseChange h)
  obtain ⟨q, w, hq⟩ := hg.cartesian.exists_lift (l.f ≫ f) _
    (by rw [baseMap_comp, l.base]; exact h.w)
  have h' : IsPullback (baseMap l.f) (baseMap q) (baseMap f) (baseMap g) := by
    rw [l.base, hq]; exact h
  exact ⟨_, l.f, q, l.cartesian, isPullback_cartesian hg.cartesian l.cartesian w.symm h', h'⟩

theorem hasPullback (hg : VFlat g) (f : X ⟶ Z) : HasPullback f g := by
  obtain ⟨_, _, _, _, h, _⟩ := hg.exists_square f
  exact h.hasPullback

theorem base_square (hg : VFlat g) (h : IsPullback p q f g) :
    IsPullback (baseMap p) (baseMap q) (baseMap f) (baseMap g) := by
  obtain ⟨_, _, _, _, h', hb⟩ := hg.exists_square f
  have : PreservesLimit (cospan f g) D.baseFunctor := h'.preservesLimit_cospan_iff.mpr hb
  exact h.map D.baseFunctor

theorem baseChange (hg : VFlat g) (h : IsPullback p q f g) : VFlat p := by
  refine ⟨?_, hg.flat.baseChange (hg.base_square h)⟩
  obtain ⟨_, _, _, hp, h', _⟩ := hg.exists_square f
  rw [← h.isoIsPullback_hom_fst _ _ h']
  exact (Cartesian.of_iso _).comp hp

theorem map_square (hg : VFlat g) (F : DisplayMap D E) [IsSiteMap F]
    (h : IsPullback p q f g) :
    IsPullback (F.map p) (F.map q) (F.map f) (F.map g) := by
  apply isPullback_cartesian (hg.map F).cartesian ((hg.baseChange h).map F).cartesian
  · rw [← F.map_comp, ← F.map_comp, h.w]
  · simp only [F.base_map]
    exact hg.base_square h

end VFlat
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
