module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.PseudoDeck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckMap

/-!
# A central flow in the index category acts on the whole diagram
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k]
variable {C : Type} [SmallCategory C] (P : Pseudo k C) {i j l : C}

variable {P}

theorem shift_cancel (f : i ⟶ j) (X : (P.obj i).Test) {Y : P.total.Test}
    (a b : (P.incl j).obj ((P.map f).obj X) ⟶ Y) (h : a.idx = b.idx)
    (e : P.shift f X ≫ a = P.shift f X ≫ b) : a = b := by
  obtain ⟨g,u,rfl⟩ : ∃ g u, a = arr g u := ⟨_,_,rfl⟩
  obtain ⟨v,rfl⟩ := exists_arr b (f := g) h.symm
  rw [shift, arr_comp_arr _ _ _ _ rfl, arr_comp_arr _ _ _ _ rfl, arr_inj,
    DisplayMap.map_id, Category.id_comp, Category.id_comp, cancel_epi] at e
  exact (arr_inj).mpr e

theorem shift_factor (f : i ⟶ j) (X : (P.obj i).Test) {Y : P.total.Test}
    (a : (P.incl i).obj X ⟶ Y) (g : j ⟶ Y.data.idx) (e : f ≫ g = a.idx) :
    ∃ b, P.shift f X ≫ b = a ∧ b.idx = g :=
  ⟨arr g (inv (P.mult f g e X) ≫ a.val), by
    rw [shift, arr_comp_arr _ _ _ _ e, DisplayMap.map_id,
      Category.id_comp, IsIso.hom_inv_id_assoc]; rfl, rfl⟩

/-- Flow in the indexing category. -/
structure Flow (C : Type) [SmallCategory C] (H : Type) [Group H] where
  time (i : C) : H →* End i
  central {i j : C} (f : i ⟶ j) (x : H) : time i x ≫ f = f ≫ time j x

variable (P) {H : Type} [Group H] (t : Flow C H)

/-- Quotienting each node. -/
abbrev orbit (i) := (P.deck (t.time i)).quot

namespace Orbit

abbrev incl (i) := (P.deck (t.time i)).incl
abbrev up {i : C} := (P.deck (t.time i)).up
abbrev total (i) := P.deckIncl (t.time i)
abbrev tag {i : C} {X Y : (P.orbit t i).Test} := (P.deck (t.time i)).tag (X := X) (Y := Y)

variable {P t}

@[simp] theorem idx {X Y : (P.orbit t i).Test} (a : X ⟶ Y) :
    ((total P t i).map a).idx = t.time i (tag P t a) := DeckArr.idx a

@[simp] theorem total_incl {X Y : (P.obj i).Test} (a : X ⟶ Y) :
    (total P t i).map ((incl P t i).map a) = (P.incl i).map a := rfl

variable (P t)

abbrev obj (f : i ⟶ j) (X : (P.orbit t i).Test) : (P.orbit t j).Test :=
  (incl P t j).obj ((P.map f).obj (up P t X))


def edge (f : i ⟶ j) (X : (P.orbit t i).Test) :
    (total P t i).obj X ⟶ (total P t j).obj (obj P t f X) :=
  P.shift f _

variable {P t} {X Y Z : (P.orbit t i).Test}

@[simp] theorem edge_idx (f : i ⟶ j) (X) : (edge P t f X).idx = f := rfl

@[simp] theorem edge_base (f : i ⟶ j) (X) :
    baseMap (edge P t f X) = 𝟙 X.base := shift_base ..

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_map (f : i ⟶ j) (a : X ⟶ Y) :
    ∃ b : obj P t f X ⟶ obj P t f Y, tag P t b = tag P t a ∧
      edge P t f X ≫ (total P t j).map b = (total P t i).map a ≫ edge P t f Y := by
  obtain ⟨b, hb, e⟩ := shift_factor f (up P t X) ((total P t i).map a ≫ edge P t f Y)
    (t.time j (tag P t a)) (by rw [comp_idx, edge_idx,idx]; exact (t.central ..).symm)
  exact ⟨⟨_, b, e⟩, rfl, hb⟩

variable (P t)
def map (f : i ⟶ j) {X Y : (P.orbit t i).Test} (a : X ⟶ Y) :
    obj P t f X ⟶ obj P t f Y := (exists_map f a).choose

variable {P t}
@[simp] theorem tag_map (f : i ⟶ j) (a : X ⟶ Y) :
    tag P t (map P t f a) = tag P t a := (exists_map ..).choose_spec.1

@[reassoc]
theorem edge_map (f : i ⟶ j) (a : X ⟶ Y) :
    edge P t f X ≫ (total P t j).map (map P t f a) = (total P t i).map a ≫ edge P t f Y :=
  (exists_map ..).choose_spec.2

theorem ext (f : i ⟶ j) {W} {a b : obj P t f X ⟶ W} (h : tag P t a = tag P t b)
    (e : edge P t f X ≫ (total P t j).map a = edge P t f X ≫ (total P t j).map b) :
    a = b := by
  have ha : ((total P t j).map a).idx = ((total P t j).map b).idx := by rw [idx,idx,h]
  exact DeckArr.ext h (shift_cancel f (up P t X) _ _ ha e)

@[simp] theorem tag_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    tag P t (a ≫ b) = tag P t b * tag P t a := rfl

@[simp] theorem tag_incl {A B : (P.obj i).Test} (a : A ⟶ B) :
    tag P t ((incl P t i).map a) = 1 := rfl

@[simp] theorem map_id (f : i ⟶ j) (X) : map P t f (𝟙 X) = 𝟙 _ := by
  apply ext f
  · rw [tag_map]; simp [tag]
  · rw [edge_map]; simp

@[simp] theorem map_comp (f : i ⟶ j) (a : X ⟶ Y) (b : Y ⟶ Z) :
    map P t f (a ≫ b) = map P t f a ≫ map P t f b := by
  apply ext f
  · simp
  · rw [edge_map, DisplayMap.map_comp, Category.assoc,
      DisplayMap.map_comp, edge_map_assoc, edge_map]

@[simp] theorem map_base (f : i ⟶ j) (a : X ⟶ Y) :
    baseMap (map P t f a) = baseMap a := by
  have h := congrArg baseMap (edge_map f a)
  simpa using h

variable (t)

theorem map_incl (f : i ⟶ j) {A B : (P.obj i).Test} (a : A ⟶ B) :
    map P t f ((incl P t i).map a) = (incl P t j).map ((P.map f).map a) := by
  apply ext f
  · rw [tag_map]; rfl
  · rw [edge_map]; exact shift_nat f a

variable (P)

abbrev unit {i : C} (X : (P.orbit t i).Test) : obj P t (𝟙 i) X ⟶ X :=
  (incl P t i).map (P.unit _)

abbrev mult (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h) (X : (P.orbit t i).Test) :
    obj P t h X ⟶ obj P t g (obj P t f X) :=
  (incl P t l).map (P.mult f g e _)

@[reassoc]
theorem edge_unit (X) : edge P t (𝟙 i) X ≫ (total P t i).map (unit P t X) = 𝟙 _ :=
  shift_unit ..

@[reassoc]
theorem edge_mult (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h) (X) :
    edge P t h X ≫ (total P t l).map (mult P t f g e X) =
      edge P t f X ≫ edge P t g (obj P t f X) :=
  (shift_comp_shift P f g e _).symm

@[simp] theorem tag_unit (X : (P.orbit t i).Test) : tag P t (unit P t X) = 1 := rfl

@[simp] theorem tag_mult (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h) (X) :
    tag P t (mult P t f g e X) = 1 := rfl

variable {P t}

theorem unit_nat (a : X ⟶ Y) :
    map P t (𝟙 i) a ≫ unit P t Y = unit P t X ≫ a := by
  apply ext (𝟙 i)
  · simp
  · simp [edge_map_assoc, edge_unit, edge_unit_assoc]

set_option backward.isDefEq.respectTransparency.types false in
theorem mult_nat (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h) (a : X ⟶ Y) :
    map P t h a ≫ mult P t f g e Y =
      mult P t f g e X ≫ map P t g (map P t f a) := by
  apply ext h
  · simp
  · simp only [DisplayMap.map_comp, edge_map_assoc, edge_map, edge_mult, edge_mult_assoc]

variable (P t)

abbrev onMap (f : i ⟶ j) : DisplayMap (P.orbit t i) (P.orbit t j) where
  data X := (obj P t f X).data
  map' := map P t f
  map_id' := map_id f
  map_comp' := map_comp f
  base_map' := map_base f

instance (f : i ⟶ j) [IsSiteMap (P.map f)] : IsSiteMap (onMap P t f) := by
  apply Deck.isSiteMap
  intro X Y a ha hc
  change Cartesian (map P t f ((incl P t i).map a))
  rw [map_incl]
  exact Deck.cartesian_incl _ (IsSiteMap.cartesian ha hc)

theorem left (f : i ⟶ j) (X) :
    mult P t (𝟙 i) f (Category.id_comp _) X ≫ map P t f (unit P t X) = 𝟙 _ := by
  refine (congrArg (_ ≫ ·) (map_incl t f (P.unit (up P t X)))).trans ?_
  have h := congrArg (incl P t j).map (P.unit_left f (up P t X))
  rw [DisplayMap.map_comp, DisplayMap.map_id] at h
  exact h

theorem right (f : i ⟶ j) (X) :
    mult P t f (𝟙 j) (Category.comp_id _) X ≫ unit P t (obj P t f X) = 𝟙 _ := by
  have h := congrArg (incl P t j).map (P.unit_right f (up P t X))
  rw [DisplayMap.map_comp, DisplayMap.map_id] at h
  exact h

theorem assoc {k' : C} (f : i ⟶ j) (g : j ⟶ l) (h : l ⟶ k')
    {p q r} (ep : f ≫ g = p) (eqn : g ≫ h = q) (el : p ≫ h = r) (er : f ≫ q = r)
    (X) :
    mult P t p h el X ≫ map P t h (mult P t f g ep X) =
    mult P t f q er X ≫ mult P t g h eqn (obj P t f X) := by
  refine (congrArg (_ ≫ ·) (map_incl t h (P.mult f g ep (up P t X)))).trans ?_
  have e := congrArg (incl P t k').map (P.assoc f g h ep eqn el er (up P t X))
  rw [DisplayMap.map_comp, DisplayMap.map_comp] at e
  exact e

end Orbit

/-- Pseudodiagram on quotients. -/
abbrev flowQuot : Pseudo k C where
  obj := orbit P t
  map := Orbit.onMap P t
  unit := Orbit.unit P t
  mult := Orbit.mult P t
  unit_base X := ((Orbit.incl _ _ _).base_map _).trans (P.unit_base _)
  mult_base f g _ e X := ((Orbit.incl _ _ _).base_map _).trans (P.mult_base f g e _)
  unit_iso X := by
    change IsIso ((Orbit.incl P t _).functor.map (P.unit (Orbit.up P t X)))
    infer_instance
  mult_iso f g _ e X := by
    change IsIso ((Orbit.incl P t _).functor.map (P.mult f g e (Orbit.up P t X)))
    infer_instance
  unit_nat := Orbit.unit_nat
  mult_nat f g _ e _ _ a := Orbit.mult_nat f g e a
  unit_left := Orbit.left P t
  unit_right := Orbit.right P t
  assoc := Orbit.assoc P t

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo
