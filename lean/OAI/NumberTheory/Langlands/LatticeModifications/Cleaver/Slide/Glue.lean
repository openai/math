module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Splice

/-! # Gluing the two receipts in a common window -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
open _root_.CategoryTheory DG Lab Probe

variable {ι κ σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι} {t : Stencil σ κ}
variable {L : Lab ι} {U : Studio ι} {V : Studio κ} {m : Seal.Mode}
variable {P : U.test.Pencil d s} {Q : V.test.Pencil d t}
variable {A : Mint V.heart} {α : AF U.heart.C V.heart.C}
variable {e : U.seed.Map V.seed}
variable {W : Venue L}
variable {θ : ((U.stage L).sec m).C ⟶ W.C}
variable {g : V.test.Rep A.metal.C ⟶ W.C}
variable (s₀ : RollSlide P Q A α e)
    (w : ((U.stage L).gen m).post θ.h ≅ ((V.shadow A).pre e).post g.h)
    (x : U.Sightline L m (A.pull α))
    (y : PaidEye A)
    {R : Metal} {F : A.metal.C ⟶ R.C}
    {J : Light W.C R d}

open Cache Filter
variable {K : Type} [GeneralizedBooleanAlgebra K]

variable [RoofLaw] {s₀ w x y} (win : Window s₀ w x y R F J)
variable {Ω : K} {i : U.seed.Obj}
variable {r : Row K ((U.stage L).sec m).C.Obj} {p : Row K (V.test.Rep A.metal.C).Obj}
variable {f : r.src ≅ ((U.stage L).gen m).obj i} {k : p.src ≅ (V.shadow A).obj (e.obj i)}


section
variable {B C D E : Type} [SmallCategory B] [SmallCategory C]
  [SmallCategory D] [SmallCategory E]
  (h : B ⥤ C) (j : B ⥤ D)
  (l : C ⥤ E) (r : D ⥤ E)
  (a : h ⋙ l ≅ j ⋙ r)

omit [RoofLaw] in
private theorem leg {x y : B} (f : x ⟶ y) {z : D} (g : j.obj y ⟶ z) :
    a.hom.app x ≫ r.map (j.map f ≫ g) =
      l.map (h.map f) ≫ a.hom.app y ≫ r.map g := by
  rw [Functor.map_comp]
  exact (a.hom.naturality_assoc f _).symm

end

section
variable {C D E : Type} [SmallCategory C]
  [SmallCategory D] [SmallCategory E]
  {x y a b : C} {s t u v z : D}
  (l : C ⥤ E) (r : D ⥤ E)
omit [RoofLaw] in
private theorem join
    (f : a ⟶ x) (g : b ≅ y) (p : x ⟶ y)
    (α : l.obj x ⟶ r.obj s) (β : l.obj y ⟶ r.obj t)
    (c : s ⟶ u) (d : t ⟶ v)
    (m : v ⟶ u) (i : u ⟶ z) (j : v ⟶ z)
    (sq : α ≫ r.map c = l.map p ≫ β ≫ r.map (d ≫ m))
    (turn : m ≫ i = j) :
    l.map f ≫ α ≫ r.map (c ≫ i) =
      l.map (f ≫ p ≫ g.inv) ≫ l.map g.hom ≫ β ≫ r.map (d ≫ j) := by
  rw [Functor.map_comp, ← Category.assoc α, sq,
      ← Category.assoc _ (l.map g.hom), ← l.map_comp,
      Category.assoc f, Category.assoc p, Iso.inv_hom_id, Category.comp_id, l.map_comp]
  simp only [Category.assoc, ← r.map_comp, turn]

end

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

include win

theorem Splice.sun {a} (h : Splice s₀ x y F Ω r p f k a) :
    Sun Ω R (r.map (θ.h ⋙ Light.trace J a)) (p.map (g.h ⋙ Light.trace J a))
      ((Light.trace J a).mapIso (fuse w f k)) := by
  refine h.gilt.sun
    (r.moveIso (win.plain a) ≪≫ Row.mapIso h.old F.h)
    (p.moveIso (win.paid a) ≪≫ Row.mapIso h.new F.h) _ ?_
  change (win.plain a).hom.app _ ≫ F.h.map h.old.hom.src =
    _ ≫ (win.paid a).hom.app _ ≫ F.h.map h.new.hom.src
  rw [h.bare, h.paid, leg, leg]
  exact join (Light.trace J a) F.h (θ.h.map f.hom) (g.h.mapIso k) (w.hom.app i)
    _ _ _ _ (s₀.iso i a h.live).hom _ _
    (win.square i a h.live) h.transfer

theorem sunny
    (h : ∀ᶠ z in atTop, Nonempty (Splice s₀ x y F Ω r p f k (bundle d z))) :
    Sunny (Scanner.scan R J) Ω (r.map θ.h) (p.map g.h) (fuse w f k) :=
  h.mono fun _ d => d.some.sun win

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
