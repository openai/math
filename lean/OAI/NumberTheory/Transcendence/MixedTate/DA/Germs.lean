module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Defs
public import OAI.NumberTheory.Transcendence.Deep.Et.Basis
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Étale germs

We use the small directed neighborhood bases of `Deep.Et`.
For every geometric point on a smooth scheme we get the functor
`Germ` on smooth schemes: germs of maps from the neighborhoods.
It maps to geometric points, cartesian w.r.t. étale maps.

Hence sends Nisnevich squares to pushouts; the finite Galois-type
covers to orbit sets.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DA

structure Focus (k : Type) [Field k] where
  X : SmFT k
  pt : X.X.GeomPt

namespace Focus

variable {k : Type} [Field k] (b : Focus k)

abbrev B := b.pt.basis
abbrev I := b.B.Idx
abbrev E := b.pt.Ω

variable {Y Z W : SmFT k}

/-- Neighborhood as an object of the site. -/
@[implicit_reducible] def nb (i : b.I) : SmFT k where
  X := Sp (b.B.ring i)
  π := b.B.map i ≫ b.X.π
  sft := {}
  smooth := inferInstance

def base (i : b.I) : b.nb i ⟶ b.X := ⟨⟨b.B.map i,rfl⟩⟩

lemma etale (i : b.I) : Etale (b.base i).base.hom := b.B.et i

def point (i : b.I) : Sp b.E ⟶ (b.nb i).X := (b.B.pt i).hom

lemma base_point (i : b.I) : (b.base i).base.hom (b.point i default) = b.pt.center :=
  congrArg (fun f : Sp b.E ⟶ b.X.X => f default) (b.B.pt i).fac

def res {i j : b.I} (h : i ≤ j) : b.nb j ⟶ b.nb i :=
  ⟨⟨b.B.trans h, b.B.trans_map_assoc h _⟩⟩

lemma res_base {i j : b.I} (h : i ≤ j) : b.res h ≫ b.base i = b.base j :=
  SmFT.Hom.ext (SFT.Hom.ext (b.B.trans_map h))

@[simp] lemma res_refl (i : b.I) : b.res (le_refl i) = 𝟙 _ :=
  SmFT.Hom.ext (SFT.Hom.ext (b.B.trans_id _))

lemma res_trans {i j t : b.I} (h : i ≤ j) (g : j ≤ t) :
    b.res (h.trans g) = b.res g ≫ b.res h :=
  SmFT.Hom.ext (SFT.Hom.ext (b.B.trans_comp h g).symm)

@[reassoc] lemma point_res {i j : b.I} (h : i ≤ j) :
    b.point j ≫ (b.res h).base.hom = b.point i := b.B.pt_trans h

@[implicit_reducible] def nbDiagram : b.I ⥤ (SmFT k)ᵒᵖ where
  obj i := Opposite.op (b.nb i)
  map f := (b.res (leOfHom f)).op
  map_id _ := congrArg Quiver.Hom.op (b.res_refl _)
  map_comp f g := congrArg Quiver.Hom.op (b.res_trans (leOfHom f) (leOfHom g))

@[implicit_reducible] def diagram (Y : SmFT k) : b.I ⥤ Type :=
  b.nbDiagram ⋙ yoneda.obj Y

def Germ (Y : SmFT k) : Type := colimit (b.diagram Y)

def of {i : b.I} (f : b.nb i ⟶ Y) : b.Germ Y := colimit.ι (b.diagram Y) i f

lemma of_eq_iff {i j : b.I} (f : b.nb i ⟶ Y) (g : b.nb j ⟶ Y) :
    b.of f = b.of g ↔
      ∃ (t : b.I) (h : i ≤ t) (w : j ≤ t), b.res h ≫ f = b.res w ≫ g :=
  (Types.FilteredColimit.colimit_eq_iff (b.diagram Y) (xi := f) (xj := g)).trans (by
    constructor
    · rintro ⟨_,a,u,e⟩
      exact ⟨_, leOfHom a, leOfHom u, e⟩
    · rintro ⟨_,a,u,e⟩
      exact ⟨_, homOfLE a, homOfLE u, e⟩)

lemma surj (x : b.Germ Y) : ∃ (i : b.I) (f : b.nb i ⟶ Y), b.of f = x :=
  Types.jointly_surjective _ (colimit.isColimit (b.diagram Y)) x

lemma of_res {i j : b.I} (h : i ≤ j) (f : b.nb i ⟶ Y) :
    b.of (b.res h ≫ f) = b.of f :=
  (b.of_eq_iff ..).mpr ⟨j,le_refl _,h,by simp⟩

section

variable {D : Type} (a : ∀ i, (b.nb i ⟶ Y) → D)
  (ha : ∀ {i j} (h : i ≤ j) f, a j (b.res h ≫ f) = a i f)

include ha in
def cocone : Cocone (b.diagram Y) where
  pt := D
  ι :=
    { app := fun i => ↾(a i)
      naturality := fun _ _ t => ConcreteCategory.hom_ext _ _ (ha (leOfHom t)) }

def desc : b.Germ Y → D := colimit.desc _ (b.cocone a ha)

@[simp] lemma desc_of {i : b.I} (f : b.nb i ⟶ Y) :
    b.desc a ha (b.of f) = a i f :=
  ConcreteCategory.congr_hom (colimit.ι_desc (b.cocone a ha) i) f

end

def map (p : Y ⟶ Z) : b.Germ Y → b.Germ Z :=
  b.desc (fun _ f => b.of (f ≫ p)) (fun h f => by rw [Category.assoc, b.of_res])

@[simp] lemma map_of {i : b.I} (p : Y ⟶ Z) (f : b.nb i ⟶ Y) :
    b.map p (b.of f) = b.of (f ≫ p) := desc_of ..

@[simp] lemma map_id (x : b.Germ Y) : b.map (𝟙 Y) x = x := by
  obtain ⟨_,_,rfl⟩ := b.surj x; simp

lemma map_comp (p : Y ⟶ Z) (q : Z ⟶ W) (x : b.Germ Y) :
    b.map (p ≫ q) x = b.map q (b.map p x) := by
  obtain ⟨_,_,rfl⟩ := b.surj x; simp

def center : b.Germ Y → Y.X.pt b.E :=
  b.desc (fun i f => ⟨b.point i ≫ f.base.hom⟩)
    (fun h f => by simp [point_res_assoc])

@[simp] lemma center_of {i : b.I} (f : b.nb i ⟶ Y) :
    (b.center (b.of f)).hom = b.point i ≫ f.base.hom := by
  simp only [center, desc_of]

lemma center_map (p : Y ⟶ Z) (x : b.Germ Y) :
    b.center (b.map p x) = p.base.hom.pt (b.center x) := by
  obtain ⟨_,_,rfl⟩ := b.surj x
  exact Scheme.pt.ext (by simp [Scheme.Hom.pt])

lemma refine {i : b.I} {T : Scheme} (f : T ⟶ (b.nb i).X) [Etale f] (x : Sp b.E ⟶ T)
    (e : x ≫ f = b.point i) :
    ∃ (j : b.I) (h : i ≤ j) (g : (b.nb j).X ⟶ T),
      g ≫ f = (b.res h).base.hom ∧ b.point j ≫ g = x :=
  b.B.dominates i f ⟨x,e⟩

lemma lift (p : Y ⟶ Z) [Etale p.base.hom]
    (x : b.Germ Z) (y : Y.X.pt b.E) (h : p.base.hom.pt y = b.center x) :
    ∃ z : b.Germ Y, b.map p z = x ∧ b.center z = y := by
  obtain ⟨i,f,rfl⟩ := b.surj x
  have eq : b.point i ≫ f.base.hom = y.hom ≫ p.base.hom :=
    (b.center_of f).symm.trans (congrArg Scheme.pt.hom h.symm)
  obtain ⟨j,t,g,gfst,gv⟩ := b.refine (pullback.fst f.base.hom p.base.hom)
    (pullback.lift _ _ eq) (pullback.lift_fst ..)
  let z := g ≫ pullback.snd f.base.hom p.base.hom
  have w : z ≫ p.base.hom = (b.res t ≫ f).base.hom := by
    dsimp [z]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, gfst]
  have un : z ≫ Y.π = (b.nb j).π := by
    rw [← p.base.over, ← Category.assoc, w, SFT.Hom.over]
  let g' : b.nb j ⟶ Y := ⟨⟨z,un⟩⟩
  have e : g' ≫ p = b.res t ≫ f := SmFT.Hom.ext (SFT.Hom.ext w)
  refine ⟨b.of g',by rw [b.map_of,e,b.of_res],Scheme.pt.ext ?_⟩
  rw [b.center_of]
  unfold g' z
  dsimp
  rw [← Category.assoc, gv, pullback.lift_snd]

private lemma ext_aux (p : Y ⟶ Z) [Etale p.base.hom] {i : b.I} (f g : b.nb i ⟶ Y)
    (e : f ≫ p = g ≫ p) (c : b.center (b.of f) = b.center (b.of g)) :
    b.of f = b.of g := by
  have : IsOpenImmersion (equalizer.ι f.base.hom g.base.hom) :=
    OverPoint.isOpenImmersion_equalizer p.base.hom (congrArg (·.base.hom) e)
  have w : b.point i ≫ f.base.hom = b.point i ≫ g.base.hom := by
    rw [← b.center_of, ← b.center_of, c]
  obtain ⟨j,h,t,a,_⟩ := b.refine (equalizer.ι ..) (equalizer.lift _ w) (equalizer.lift_ι ..)
  refine (b.of_eq_iff ..).mpr ⟨j,h,h,SmFT.Hom.ext (SFT.Hom.ext ?_)⟩
  dsimp
  rw [← a, Category.assoc, equalizer.condition, Category.assoc]

lemma joint (p : Y ⟶ Z) [Etale p.base.hom] {x y : b.Germ Y}
    (e : b.map p x = b.map p y) (c : b.center x = b.center y) : x = y := by
  obtain ⟨_,f,rfl⟩ := b.surj x
  obtain ⟨_,g,rfl⟩ := b.surj y
  rw [map_of, map_of, of_eq_iff] at e
  obtain ⟨_,h,w,e⟩ := e
  rw [← b.of_res h f, ← b.of_res w g] at c ⊢
  exact b.ext_aux p _ _ (by simpa) c

lemma map_mono (f : Y ⟶ Z) [Mono f.base.hom] : Function.Injective (b.map f) := by
  intro x y e
  obtain ⟨_,_,rfl⟩ := b.surj x
  obtain ⟨_,_,rfl⟩ := b.surj y
  rw [map_of, map_of, of_eq_iff] at e
  obtain ⟨_,h,w,e⟩ := e
  refine (b.of_eq_iff ..).mpr ⟨_,h,w,SmFT.Hom.ext (SFT.Hom.ext ?_)⟩
  apply (cancel_mono f.base.hom).mp
  rw [← Category.assoc, ← Category.assoc] at e
  exact congrArg (·.base.hom) e

lemma mem_range (i : Y ⟶ Z) [Etale i.base.hom] (x : b.Germ Z) :
    x ∈ Set.range (b.map i) ↔ b.center x ∈ Set.range i.base.hom.pt := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(b.center_map _ _).symm⟩
  · rintro ⟨y,h⟩
    obtain ⟨_,e,_⟩ := b.lift i x y h
    exact ⟨_,e⟩

lemma nis {U : SmFT k} (i : U ⟶ Z) (p : Y ⟶ Z) (h : IsNisExcision i.base.hom p.base.hom)
    (x : b.Germ Z) (hx : x ∉ Set.range (b.map i)) : ∃! y, b.map p y = x := by
  have := h.openImm
  have := h.etale
  obtain ⟨t,e,ht⟩ := h.lifts (b.center x) (by rwa [← b.mem_range])
  obtain ⟨y,eq,ey⟩ := b.lift p x t e
  refine ⟨y,eq,fun z ez => b.joint p (ez.trans eq.symm) ?_⟩
  rw [ey]
  exact ht _ ((b.center_map _ _).symm.trans (congrArg b.center ez))

lemma pb {U V : SmFT k} {a : V ⟶ U} {d : V ⟶ Y} {i : U ⟶ Z} {p : Y ⟶ Z}
    (h : IsPullback a.base.hom d.base.hom i.base.hom p.base.hom)
    (x : b.Germ U) (y : b.Germ Y) (e : b.map i x = b.map p y) :
    ∃ z, b.map a z = x ∧ b.map d z = y := by
  obtain ⟨_,f,rfl⟩ := b.surj x
  obtain ⟨_,g,rfl⟩ := b.surj y
  rw [map_of, map_of, of_eq_iff] at e
  obtain ⟨t,r,s,e⟩ := e
  rw [← Category.assoc, ← Category.assoc] at e
  let k₀ := h.lift (b.res r ≫ f).base.hom (b.res s ≫ g).base.hom
    (congrArg (·.base.hom) e)
  have f₀ : k₀ ≫ a.base.hom = (b.res r ≫ f).base.hom := h.lift_fst ..
  let z : b.nb t ⟶ V := ⟨⟨k₀,by rw [← a.base.over, ← Category.assoc, f₀, SFT.Hom.over]⟩⟩
  have w : z ≫ a = b.res r ≫ f := SmFT.Hom.ext (SFT.Hom.ext f₀)
  have w' : z ≫ d = b.res s ≫ g := SmFT.Hom.ext (SFT.Hom.ext (h.lift_snd ..))
  exact ⟨b.of z,by rw [map_of,w,of_res], by rw [map_of,w',of_res]⟩

lemma map_surj (p : Y ⟶ Z) [Etale p.base.hom] [Surjective p.base.hom] :
    Function.Surjective (b.map p) := by
  intro x
  let z := Scheme.GeomPt.of (b.center x).hom
  obtain ⟨t⟩ := (z.nonempty_lift_iff p.base.hom).mpr (p.base.hom.surjective _)
  exact (b.mem_range _ _).mpr ⟨⟨t.hom⟩,Scheme.pt.ext t.fac⟩

lemma gal {p : Y ⟶ Z} {I : Type} {σ : I → (Y ⟶ Y)} (h : SmFT.Gal p σ)
    (x y : b.Germ Y) (e : b.map p x = b.map p y) :
    ∃ i, b.map (σ i) x = y := by
  have := h.etale
  obtain ⟨i,eq,_⟩ := h.transitive (b.center x) (b.center y)
    (by rw [← b.center_map, ← b.center_map, e])
  exact ⟨i,b.joint p (by rw [← b.map_comp,h.over,e]) ((b.center_map _ _).trans eq)⟩

lemma empty (h : IsEmpty Y.X) : IsEmpty (b.Germ Y) :=
  ⟨fun x => h.false ((b.center x).hom default)⟩

end Focus

end OAI.NumberTheory.Transcendence.DA
