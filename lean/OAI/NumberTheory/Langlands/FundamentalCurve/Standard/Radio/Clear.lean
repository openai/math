module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Signal

/-!
# The intrinsic deletion schedule
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

open Monitor
variable {k l : Type} [Field k] [Field l]

namespace Clock

variable (D : Clock k)

/-- Recognize a prime locus via its complement. Use ⊤ as harmless default if
the criterion doesn't work. -/
def light (p : Nat.Primes) : D.site.Patch := by
  classical
  exact if h : ∃! U, Signal D.deck p U ∧ Thin U then h.exists.choose else ⊤

theorem light_stands (p) : Stands D.deck (D.light p) := by
  unfold light
  split
  · rename_i h
    exact h.exists.choose_spec.1.1.2.1
  · exact fun _ => rfl

end Clock

namespace Link
variable {e : Retag k l} {D : Clock k} {E : Clock l} (q : Link e D E) (h : q.Dense)

theorem rotate (U : E.site.Patch) (t) :
    (U.view q.top).restrict (D.deck.move t) =
      (U.restrict (E.deck.move t)).view q.top := by
  refine Display.Patch.ext fun X => ?_
  obtain ⟨g,hg⟩ := E.deck.factor t _ ((q.tag (D.deck.shift t X)).trans (D.deck.tag_shift _ _))
  have b := q.base (D.deck.shift t X)
  erw [hg,baseMap_comp,E.deck.base_shift,DisplayMap.base_map,Category.id_comp,
    D.deck.base_shift,Retag.map_id] at b
  have m := U.map g
  rw [b] at m
  exact m

def Bright : Prop := ∀ p, (E.light p).view q.top = D.light p

include h
theorem light (p) : (E.light p).view q.top = D.light p := by
  unfold Dense at h
  let i := Display.Patch.viewIso q.top
  have r V t : (i V).restrict (D.deck.move t) = i (V.restrict (E.deck.move t)) :=
    q.rotate V t
  have be U : Signal D.deck p (i U) ↔ Signal E.deck p U := by
    unfold Signal Stands
    rw [i.surjective.forall,i.surjective.exists]
    simp_rw [← i.map_top, r, Ne, i.injective.eq_iff, i.le_iff_le, i.isCoatom_iff]
  have b U : Signal D.deck p (i U) ∧ Thin (i U) ↔ Signal E.deck p U ∧ Thin U :=
    and_congr (be U) (thin_view q.top U)
  have c : (∃! U, Signal D.deck p U ∧ Thin U) ↔ ∃! U, Signal E.deck p U ∧ Thin U := by
    unfold ExistsUnique
    rw [i.surjective.exists]
    simp_rw [i.surjective.forall,b,i.injective.eq_iff]
  unfold Clock.light
  split
  · rename_i s
    rw [dite_eq_left (c.mpr s)]
    exact (c.mpr s).unique ((b _).mpr s.exists.choose_spec) (c.mpr s).exists.choose_spec
  · rename_i s
    rw [dite_eq_right (mt c.mp s)]
    rfl

end Link

namespace Clock

variable (D : Clock k) (I : Cof)

def keeps (X : D.site.Test) : Prop := ∀ p ∉ I.val, (D.light p).on X = ⊤

theorem down {X Y} (f : X ⟶ Y) (h : D.keeps I Y) : D.keeps I X := fun p hp => by
  rw [← (D.light p).map f,h _ hp,preimage_top]

theorem moved (t) {X} (h : D.keeps I X) : D.keeps I ((D.deck.move t).obj X) := fun p hp => by
  change ((D.light p).restrict _).on X = _
  rw [D.light_stands p t,h _ hp]
abbrev window : Display k where
  Obj S := {x : D.site.Obj S // D.keeps I ⟨S,x⟩}
  Arr x y := D.site.Arr x.val y.val
  id x := D.site.id x.val
  comp := D.site.comp
  id_comp := D.site.id_comp
  comp_id := D.site.comp_id
  assoc := D.site.assoc
  proj := D.site.proj
  proj_id _ := D.site.proj_id _
  proj_comp := D.site.proj_comp

abbrev panel : DisplayMap (D.window I) D.site where
  data X := X.data.val
  map' f := f
  map_id' _ := rfl
  map_comp' _ _ := rfl
  base_map' _ := rfl

instance : IsPrest (D.window I) where
  cartesian {X Y} f Z := IsPrest.cartesian ((D.panel I).map f) (Z := (D.panel I).obj Z)
  hasLift Y _ p := by
    obtain ⟨x,f,c,hf⟩ := IsPrest.hasLift ((D.panel I).obj Y) p
    exact ⟨⟨x,D.down I f Y.data.property⟩, f, fun Z => c (Z := (D.panel I).obj Z), hf⟩
abbrev clear : Clock k where
  site := D.window I
  prest := inferInstance
  deck := {
    Arr X Y := D.deck.Arr ((D.panel I).obj X) ((D.panel I).obj Y)
    unit {X Y} := D.deck.unit (X := (D.panel I).obj X) (Y := (D.panel I).obj Y)
    comp := D.deck.comp
    id_comp := D.deck.id_comp
    comp_id := D.deck.comp_id
    assoc := D.deck.assoc
    unit_comp f g := D.deck.unit_comp ((D.panel I).map f) ((D.panel I).map g)
    proj := D.deck.proj
    proj_unit {X Y} := D.deck.proj_unit (X := (D.panel I).obj X) (Y := (D.panel I).obj Y)
    proj_comp := D.deck.proj_comp
    tag' := D.deck.tag'
    tag_unit' {X Y} := D.deck.tag_unit' (X := (D.panel I).obj X) (Y := (D.panel I).obj Y)
    tag_comp' := D.deck.tag_comp'
    injective {X Y} := D.deck.injective (X := (D.panel I).obj X) (Y := (D.panel I).obj Y)
    lift := D.deck.lift
    move t := {
      data X := ⟨(D.deck.move t).data ((D.panel I).obj X),D.moved I t X.data.property⟩
      map' f := (D.deck.move t).map ((D.panel I).map f)
      map_id' X := (D.deck.move t).map_id ((D.panel I).obj X)
      map_comp' f g := (D.deck.move t).map_comp ((D.panel I).map f) ((D.panel I).map g)
      base_map' f := (D.deck.move t).base_map ((D.panel I).map f) }
    shift' t X := D.deck.shift' t ((D.panel I).obj X)
    iso' t X := D.deck.iso' t ((D.panel I).obj X)
    tag_shift' t X := D.deck.tag_shift' t ((D.panel I).obj X)
    proj_shift t X := D.deck.proj_shift t ((D.panel I).obj X)
    natural' t _ _ f := D.deck.natural' t ((D.panel I).map f) }
abbrev noon : Link (.refl k) (D.clear I) D where
  top := {
    data := (D.panel I).data
    map' := (D.panel I).map
    id' _ := rfl
    comp' _ _ := rfl
    base' _ := rfl }
  arr f := f
  tag _ := rfl
  base _ := rfl
  comp _ _ := rfl
  incl _ := rfl

abbrev marks (n : ℕ ≃ I.val) : Forms.Markings (D.clear I).site :=
  fun i => (D.light (n i).val).restrict (D.panel I)

end Clock

abbrev Earlier (J I : Cof) : Prop := J.val ⊆ I.val

abbrev Clock.step (D : Clock k) {I J} (d : Earlier J I) :
    Link (.refl k) (D.clear J) (D.clear I) where
  top := {
    data X := ⟨X.data.val,fun p hp => X.data.property p (mt (@d p) hp)⟩
    map' f := f
    id' _ := rfl
    comp' _ _ := rfl
    base' _ := rfl }
  arr f := f
  tag _ := rfl
  base _ := rfl
  comp _ _ := rfl
  incl _ := rfl
namespace Link
variable {e : Retag k l} {D : Clock k} {E : Clock l} (q : Link e D E)

abbrev lands (I : Cof) (h : ∀ X, E.keeps I (q.top.obj X)) :
    Link e D (E.clear I) where
  top := {
    data X := ⟨q.top.data X,h X⟩
    map' := q.top.map
    id' := q.top.map_id
    comp' := q.top.map_comp
    base' := q.top.base_map }
  arr := q.arr
  tag := q.tag
  base := q.base
  comp := q.comp
  incl := q.incl

variable (b : q.Bright) (I : Cof)

include b in
lemma keeps (X) : E.keeps I (q.top.obj X) ↔ D.keeps I X := by
  unfold Clock.keeps
  unfold Bright at b
  simp_rw [← b]

abbrev night : Link e (D.clear I) (E.clear I) :=
  ((D.noon I).thenGo q).lands I fun X => (q.keeps b I ((D.panel I).obj X)).mpr X.data.property

theorem night_dense (h : q.Dense) : (q.night b I).Dense := by
  unfold Dense at *
  exact {
    cover Y := ((E.noon I).top.comapLocally (q.top.hit ((E.noon I).top.obj Y))).mono
      (by
        rintro Z f ⟨X,a,t,c⟩
        have hx : D.keeps I X :=
          (q.keeps b I X).mp (E.down I t Y.data.property)
        exact ⟨⟨_,X.data,hx⟩,a,t,c⟩)
    full {X Y} f := ((D.noon I).top.comapLocally
      (IsDenseView.full (F := q.top) (X := ((D.noon I).top.obj X))
        (Y := ((D.noon I).top.obj Y)) f)).mono (by rintro Z a ⟨b,c⟩; exact ⟨b,c⟩)
    faithful {X Y} f g eq := (D.noon I).top.comapLocally
      (IsDenseView.faithful (F := q.top) ((D.noon I).top.map f) ((D.noon I).top.map g) eq) }

end Link
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
