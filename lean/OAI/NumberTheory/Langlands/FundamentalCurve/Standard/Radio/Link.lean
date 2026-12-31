module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Deck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape

/-!
# Comparisons in clock geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

variable {k l m : Type} [Field k] [Field l] [Field m]

/-- The basic intrinsic input: curve with flow (fppf stack via presentation).
A clock action is abstract, with no continuity required. -/
structure Clock (k : Type) [Field k] where
  site : Display k
  prest : IsPrest site
  deck : Deck site Time

attribute [instance] Clock.prest

abbrev Clock.floor (D : Clock k) := D.deck.quot

variable {e : Retag k l} {D : Clock k} {E : Clock l}

abbrev Clock.foot (E : Clock k) (X : E.site.Test) := E.deck.incl.obj X

/-- Equivariant map (ladder across base fields). -/
structure Link (e : Retag k l) (D : Clock k) (E : Clock l) where
  top : View e D.site E.site
  arr {X Y : D.floor.Test} (f : X ⟶ Y) :
    E.foot (top.obj (D.deck.up X)) ⟶ E.foot (top.obj (D.deck.up Y))
  tag {X Y : D.floor.Test} (f : X ⟶ Y) : E.deck.tag (arr f) = D.deck.tag f
  base {X Y : D.floor.Test} (f : X ⟶ Y) : baseMap (arr f) = e.map (baseMap f)
  comp {X Y Z : D.floor.Test} (f : X ⟶ Y) (g : Y ⟶ Z) :
    arr (f ≫ g) = arr f ≫ arr g
  incl {X Y : D.site.Test} (f : X ⟶ Y) : arr (D.deck.incl.map f) = E.deck.incl.map (top.map f)


abbrev thenView {e' : Retag l m} {X : Display k} {Y : Display l} {Z : Display m}
    (a : View e X Y) (b : View e' Y Z) : View (e.trans e') X Z where
  data T := b.data (a.obj T)
  map' f := b.map (a.map f)
  id' _ := by simp
  comp' _ _ := by simp
  base' _ := by rw [View.base_map,View.base_map]; rfl

namespace Link
variable (q : Link e D E)

abbrev below : View e D.floor E.floor where
  data X := (E.foot (q.top.obj (D.deck.up X))).data
  map' := q.arr
  id' X := (q.incl (𝟙 (D.deck.up X))).trans (by rw [View.map_id]; rfl)
  comp' := q.comp
  base' := q.base

variable {e' : Retag l m} {F : Clock m}
abbrev thenGo (r : Link e' E F) : Link (e.trans e') D F where
  top := thenView q.top r.top
  arr f := r.arr (q.arr f)
  tag _ := (r.tag _).trans (q.tag _)
  comp _ _ := by simp [comp]
  incl _ := by erw [incl,incl]
  base _ := by erw [base,base]; rfl
abbrev refl (D : Clock k) : Link (.refl k) D D where
  top := (DisplayMap.id _).view
  arr f := f
  tag _ := rfl
  base _ := rfl
  comp _ _ := rfl
  incl _ := rfl

def Dense := IsDenseView q.top

theorem refl_dense (D : Clock k) : (refl D).Dense :=
  inferInstanceAs (IsDenseView (DisplayMap.id D.site).view)

theorem go_dense (r : Link e' E F) (hq : q.Dense) (hr : r.Dense) : (q.thenGo r).Dense := by
  unfold Dense at *
  exact inferInstanceAs (IsDenseView (q.top.comp r.top))

end Link

structure Cell {X : Display k} {Y : Display l} (A B : View e X Y) where
  app (T) : A.obj T ⟶ B.obj T
  base (T) : baseMap (app T) = 𝟙 _
  natural {T U} (f : T ⟶ U) : app T ≫ B.map f = A.map f ≫ app U

namespace Cell
variable {X : Display k} {Y : Display l} {Z : Display m} {A B C : View e X Y}

instance [IsPrest Y] (v : Cell A B) (T) : IsIso (v.app T) :=
  (IsPrest.cartesian _).isIso (by rw [base]; exact inferInstanceAs (IsIso (𝟙 _)))

def trans (v : Cell A B) (w : Cell B C) : Cell A C where
  app T := v.app T ≫ w.app T
  base _ := by rw [baseMap_comp,base,base,Category.id_comp]
  natural _ := by rw [Category.assoc,w.natural,← Category.assoc,v.natural,Category.assoc]
def symm [IsPrest Y] (v : Cell A B) : Cell B A where
  app T := inv (v.app T)
  base _ := by simp [base]
  natural _ := by rw [IsIso.inv_comp_eq,← Category.assoc,natural,Category.assoc]; simp

def pre {e' : Retag m k} (v : Cell A B) (i : View e' Z X) :
    Cell (thenView i A) (thenView i B) where
  app T := v.app (i.obj T)
  base _ := v.base _
  natural _ := v.natural _

theorem lift {e' : Retag l m} (p : View e' Y Z)
    (h : ∀ S T, Function.Bijective (p.map (X := S) (Y := T)))
    (v : Cell (thenView A p) (thenView B p)) :
    ∃ w : Cell A B, ∀ T, p.map (w.app T) = v.app T :=
  let a (T) : A.obj T ⟶ B.obj T := ((h _ _).2 (v.app T)).choose
  have hp (T) : p.map (a T) = v.app T := ((h (A.obj T) (B.obj T)).2 _).choose_spec
  ⟨{ app := a
     base T := e'.map_bijective.1 (by rw [← p.base_map,hp,v.base]; rfl)
     natural f := (h _ _).1 (by rw [p.map_comp,p.map_comp,hp,hp]; exact v.natural f) },hp⟩
end Cell

namespace Link

variable (q : Link e D E)
theorem ff (h : ∀ S T, Function.Bijective (q.top.map (X := S) (Y := T)))
    (S T) : Function.Bijective (q.below.map (X := S) (Y := T)) := by

  have iso {X Y} (f : X ⟶ Y) [IsIso f] : IsIso (q.arr f) :=
    inferInstanceAs (IsIso (q.below.functor.map f))
  suffices ∀ X Y, Function.Bijective (q.arr (X := D.foot X) (Y := D.foot Y)) from
    this (D.deck.up S) (D.deck.up T)
  intro X Y
  constructor
  · intro f g ef
    let t := D.deck.tag f
    have : D.deck.tag g = t := by rw [← q.tag,← ef,q.tag]
    obtain ⟨g,rfl⟩ := D.deck.factor t g this
    obtain ⟨f,hf⟩ := D.deck.factor t f rfl
    erw [hf,comp,comp,cancel_epi,incl,incl] at ef
    rw [hf,(h _ _).1 (E.deck.incl_injective ef)]
  · intro f
    let t := E.deck.tag f
    let x := D.deck.shift t X
    let u := E.deck.ofTag (inv (q.arr x) ≫ f) (by
      erw [E.deck.tag_comp,E.deck.tag_inv,q.tag,D.deck.tag_shift,mul_inv_cancel])
    obtain ⟨g,hg⟩ := (h _ _).2 u
    exact ⟨x ≫ D.deck.incl.map g, by
      erw [comp,incl,hg,E.deck.incl_ofTag,IsIso.hom_inv_id_assoc]⟩
end Link

structure Onto {X Y : Display k} (f : View (.refl k) X Y) : Prop where
  ff (S T) : Function.Bijective (f.map (X := S) (Y := T))
  lift (S) : ∃ (T : X.Obj S.base) (p : f.obj ⟨_,T⟩ ⟶ S), baseMap p = 𝟙 _

theorem Onto.dense {X Y : Display k} [IsPrest Y] {f : View (.refl k) X Y}
    (h : Onto f) : IsDenseView f where
  cover S := Locally.all fun _ g => by
    obtain ⟨_,p,hp⟩ := h.lift S
    have := (IsPrest.cartesian p).isIso (by rw [hp]; infer_instance)
    exact ⟨_,g ≫ inv p,p,by simp⟩
  full _ := Locally.all fun _ _ => (h.ff _ _).2 _
  faithful _ _ e := Locally.all fun _ _ => by rw [(h.ff _ _).1 e]

section
variable {X Y : Display k} [IsPrest Y] {f : View (.refl k) X Y}

private theorem inverseView (h : Onto f) :
    ∃ g, Onto g ∧ Nonempty (Cell (thenView g f) (DisplayMap.id Y).view) := by
  choose d p hp using h.lift
  let o (T : Y.Test) : X.Test := ⟨_,d T⟩
  have iso (S) := (IsPrest.cartesian (p S)).isIso (by rw [hp]; infer_instance)
  have a (S T) (r : S ⟶ T) : ∃ u : o S ⟶ o T, f.map u = p S ≫ r ≫ inv (p T) :=
    (h.ff _ _).2 _
  choose m hm using a

  let g : View (.refl k) Y X := {
    data := d
    map' := m _ _
    id' S := (h.ff _ _).1 (by rw [hm]; simp; exact (f.map_id _).symm)
    comp' r s := (h.ff _ _).1 (by rw [hm,f.map_comp,hm,hm]; simp)
    base' r := by
      have t := congrArg baseMap (show f.map (m _ _ r) ≫ p _ = p _ ≫ r by rw [hm]; simp)
      erw [baseMap_comp,f.base_map,baseMap_comp,hp,hp,Category.comp_id,Category.id_comp] at t
      exact t }
  refine ⟨g, ⟨?_,?_⟩, ⟨⟨p,hp,?_⟩⟩⟩
  · intro S T
    change Function.Bijective (m S T)
    constructor
    · intro u v e
      have t := congrArg f.map e
      rw [hm,hm,cancel_epi,cancel_mono] at t
      exact t
    · intro u
      exact ⟨inv (p S) ≫ f.map u ≫ p T, (h.ff _ _).1 (by rw [hm]; simp)⟩
  · intro T
    obtain ⟨u,e⟩ := (h.ff (o (f.obj T)) T).2 (p _)
    refine ⟨(f.obj T).data,u,?_⟩
    have t := congrArg baseMap e
    rw [f.base_map,hp] at t
    exact t
  · intro S T r
    change p S ≫ r = f.map (m S T r) ≫ p T
    rw [hm]; simp
end
namespace Link
variable {F : Clock k} (q : Link (.refl k) D F)

theorem inverse (h : Onto q.top) :
    ∃ r : Link (.refl k) F D, r.Dense ∧
      ∃ c : Cell (thenView r.below q.below) (refl F).below, ∀ X, F.deck.tag (c.app X) = 1 := by
  obtain ⟨g,hg,⟨p⟩⟩ := inverseView h
  let o X := D.foot (g.obj (F.deck.up X))
  let b (X : F.floor.Test) : q.below.obj (o X) ⟶ X :=
    F.deck.incl.map (p.app (F.deck.up X))
  have hb X : baseMap (b X) = 𝟙 _ :=
    (F.deck.incl.base_map _).trans (p.base _)
  have iso X := (IsPrest.cartesian (b X)).isIso
    (by rw [hb]; exact inferInstanceAs (IsIso (𝟙 _)))
  have a (S T) (r : S ⟶ T) : ∃ u : o S ⟶ o T, q.below.map u = b S ≫ r ≫ inv (b T) :=
    (q.ff h.ff _ _).2 _
  choose m hm using a
  have nat {S T} (r : S ⟶ T) : b S ≫ r = q.below.map (m _ _ r) ≫ b T := by rw [hm]; simp

  have tb X : F.deck.tag (b X) = 1 := F.deck.tag_incl _
  refine ⟨{
    top := g
    arr := m _ _
    comp f r := (q.ff h.ff _ _).1 (by rw [hm,View.map_comp,hm,hm]; simp)
    incl f := (q.ff h.ff _ _).1 ?_
    base f := by
      have t := congrArg baseMap (nat f).symm
      erw [baseMap_comp,q.below.base_map,baseMap_comp,hb,hb,Category.comp_id,Category.id_comp] at t
      exact t
    tag f := by
      rw [← q.tag]
      change F.deck.tag (q.below.map _) = _
      erw [hm,F.deck.tag_comp,F.deck.tag_comp,F.deck.tag_inv,tb,tb]
      simp
  },hg.dense,⟨b,hb,nat⟩,tb⟩
  apply (cancel_mono (b _)).mp
  rw [← nat]
  change _ = q.arr _ ≫ _
  erw [q.incl]
  have t := congrArg F.deck.incl.map (p.natural f)
  rw [DisplayMap.map_comp,DisplayMap.map_comp] at t
  exact t
end Link
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
