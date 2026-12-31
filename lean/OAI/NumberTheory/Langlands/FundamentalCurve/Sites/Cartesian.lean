module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


variable {k : Type} [CommRing k] {D E E' : Display k} {X Y Z : D.Test}

namespace Cartesian
variable {f : X ⟶ Y}

theorem exists_lift (h : Cartesian f) (g : Z ⟶ Y) (p : Z.base ⟶ X.base)
    (e : baseMap g = p ≫ baseMap f) :
    ∃ l : Z ⟶ X, l ≫ f = g ∧ baseMap l = p :=
  (h g p e).exists

noncomputable def lift (h : Cartesian f) (g : Z ⟶ Y) (p : Z.base ⟶ X.base)
    (e : baseMap g = p ≫ baseMap f) : Z ⟶ X :=
  (h.exists_lift g p e).choose

@[reassoc (attr := simp)]
theorem lift_fac (h : Cartesian f) (g : Z ⟶ Y) (p : Z.base ⟶ X.base)
    (e : baseMap g = p ≫ baseMap f) : h.lift g p e ≫ f = g :=
  (h.exists_lift g p e).choose_spec.1

@[simp] theorem base_lift (h : Cartesian f) (g : Z ⟶ Y) (p : Z.base ⟶ X.base)
    (e : baseMap g = p ≫ baseMap f) : baseMap (h.lift g p e) = p :=
  (h.exists_lift g p e).choose_spec.2

theorem ext (h : Cartesian f) {a b : Z ⟶ X} (hb : baseMap a = baseMap b)
    (he : a ≫ f = b ≫ f) : a = b :=
  (h (b ≫ f) (baseMap b) (baseMap_comp ..)).unique ⟨he, hb⟩ ⟨rfl, rfl⟩

theorem comp {g : Y ⟶ Z} (hf : Cartesian f) (hg : Cartesian g) : Cartesian (f ≫ g) := by
  intro W a p e
  rw [baseMap_comp, ← Category.assoc] at e
  obtain ⟨b, hb, eb⟩ := hg.exists_lift a _ e
  obtain ⟨c, hc, ec⟩ := hf.exists_lift b _ eb
  refine ⟨c, ⟨?_, ec⟩, ?_⟩
  · rw [← Category.assoc, hc, hb]
  · rintro d ⟨hd, ed⟩
    apply hf.ext (ed.trans ec.symm)
    rw [hc]
    apply hg.ext
    · rw [baseMap_comp, ed, eb]
    · rw [Category.assoc, hd, hb]

theorem of_comp {g : Y ⟶ Z} (h : Cartesian (f ≫ g)) (hg : Cartesian g) : Cartesian f := by
  intro W a p e
  obtain ⟨b, hb, eb⟩ := h.exists_lift (a ≫ g) p (by simp [e])
  refine ⟨b, ⟨?_, eb⟩, ?_⟩
  · apply hg.ext
    · rw [baseMap_comp, eb, e]
    · rw [Category.assoc, hb]
  · rintro c ⟨hc, ec⟩
    exact h.ext (ec.trans eb.symm) (by rw [hb, ← Category.assoc, hc])

end Cartesian

instance (f : X ⟶ Y) [IsIso f] : IsIso (baseMap f) := by
  change IsIso (D.baseFunctor.map f)
  infer_instance

@[simp] theorem baseMap_inv (f : X ⟶ Y) [IsIso f] :
    baseMap (inv f) = inv (baseMap f) := D.baseFunctor.map_inv f

theorem Cartesian.of_iso (f : X ⟶ Y) [IsIso f] : Cartesian f := by
  intro Z a p e
  refine ⟨a ≫ inv f, ⟨by simp, by simp [e]⟩, ?_⟩
  rintro b ⟨rfl, -⟩
  simp

@[simp] theorem Cartesian.id (X : D.Test) : Cartesian (𝟙 X) := Cartesian.of_iso _

theorem Cartesian.isIso {f : X ⟶ Y} (h : Cartesian f) (h' : IsIso (baseMap f)) :
    IsIso f := by
  obtain ⟨g, hg, eg⟩ := h.exists_lift (𝟙 Y) (inv (baseMap f)) (by simp)
  refine ⟨g, h.ext (by simp [eg]) (by simp [hg]), hg⟩

/-- Change a Cartesian lift across sources. -/
noncomputable def Cartesian.iso {p : X ⟶ Z} {q : Y ⟶ Z}
    (hp : Cartesian p) (hq : Cartesian q) (e : X.base ≅ Y.base)
    (comm : baseMap p = e.hom ≫ baseMap q) : X ≅ Y :=
  haveI : IsIso (hq.lift p e.hom comm) :=
    Cartesian.isIso (Cartesian.of_comp (by simpa) hq) (by rw [hq.base_lift]; infer_instance)
  asIso (hq.lift p e.hom comm)

@[reassoc (attr := simp)]
theorem Cartesian.iso_fac {p : X ⟶ Z} {q : Y ⟶ Z}
    (hp : Cartesian p) (hq : Cartesian q) (e : X.base ≅ Y.base)
    (comm : baseMap p = e.hom ≫ baseMap q) :
    (hp.iso hq e comm).hom ≫ q = p := hq.lift_fac _ _ comm

@[simp] theorem Cartesian.base_iso {p : X ⟶ Z} {q : Y ⟶ Z}
    (hp : Cartesian p) (hq : Cartesian q) (e : X.base ≅ Y.base)
    (comm : baseMap p = e.hom ≫ baseMap q) :
    baseMap (hp.iso hq e comm).hom = e.hom := hq.base_lift _ _ comm

/-- A Cartesian lift. -/
structure Lift (Y : D.Test) {S : Aff k} (p : S ⟶ Y.base) where
  data : D.Obj S
  f' : (⟨S, data⟩ : D.Test) ⟶ Y
  cartesian' : Cartesian f'
  base' : baseMap f' = p

variable {S : Aff k} {p : S ⟶ Y.base}
namespace Lift
variable (l : Lift Y p)

abbrev test : D.Test := ⟨_, l.data⟩
abbrev f : l.test ⟶ Y := l.f'
theorem cartesian : Cartesian l.f := l.cartesian'
@[simp] theorem base : baseMap l.f = p := l.base'
@[simp] theorem test_base : l.test.base = S := rfl

noncomputable def choose (h : HasLift Y p) : Lift Y p :=
  Classical.choice (by obtain ⟨_, _, h1, h2⟩ := h; exact ⟨⟨_, _, h1, h2⟩⟩)

noncomputable def ofFlat [IsSite D] (Y : D.Test) (p : S ⟶ Y.base)
    (hf : IsFlatMap p) : Lift Y p := choose (IsSite.hasLift _ _ hf)

noncomputable def ofPrest [IsPrest D] (Y : D.Test) (p : S ⟶ Y.base) : Lift Y p :=
  choose (IsPrest.hasLift _ _)

noncomputable def lift (a : X ⟶ Y) (q : X.base ⟶ S)
    (e : baseMap a = q ≫ p) : X ⟶ l.test :=
  l.cartesian.lift a q (by simp [e])

@[reassoc (attr := simp)] theorem lift_fac (a : X ⟶ Y) (q : X.base ⟶ S)
    (e : baseMap a = q ≫ p) : l.lift a q e ≫ l.f = a := l.cartesian.lift_fac ..

@[simp] theorem base_lift (a : X ⟶ Y) (q : X.base ⟶ S)
    (e : baseMap a = q ≫ p) : baseMap (l.lift a q e) = q := l.cartesian.base_lift ..

end Lift

theorem DisplayMap.cartesian (F : DisplayMap D E) [IsSiteMap F] {f : X ⟶ Y}
    (h : Cartesian f) (hf : IsFlatMap (baseMap f)) :
    Cartesian (F.map f) := IsSiteMap.cartesian hf h

instance : IsSiteMap (DisplayMap.id D) := ⟨fun _ h => h⟩

instance (F : DisplayMap D E) (G : DisplayMap E E') [IsSiteMap F] [IsSiteMap G] :
    IsSiteMap (F.comp G) := ⟨fun h h' => G.cartesian (F.cartesian h' h) (by simpa)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
