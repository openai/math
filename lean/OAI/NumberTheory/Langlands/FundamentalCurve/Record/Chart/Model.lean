module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display
import Mathlib.CategoryTheory.Localization.Construction

/-!
# Record chart presentation

A record chart presents a category fibered in groupoids over affine tests. This is
the presentation of `fc:stack:chart` (prior to stackification). For convenience
we present the **total** category by generators and relations. One generator per
commuting square between chart-valued points and a row reindexing; we impose
identity and composition, then formally invert vertical row arrows.
-/

noncomputable section

public section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart

universe v u

variable {k : Type} [CommRing k] {κ : Cardinal.{0}} (X : Chart κ (Aff k))

@[expose] section

/-- An affine-valued point of the chart, i.e. an object of the presentation. -/
structure Point (S : Aff k) : Type 1 where
  val : S ⟶ X.obj

/-- A raw arrow is a commuting square, with specified move. -/
structure Square {S T : Aff k} (a : X.Point S) (b : X.Point T) : Type 1 where
  base : S ⟶ T
  move : X.Move
  square : a.val ≫ X.act move = base ≫ b.val

/-- Before freely inverting moves. -/
def raw : Display k where
  Obj := X.Point
  Arr := X.Square
  id a := ⟨𝟙 _, Placement.refl _, by rw [X.act_refl]; simp⟩
  comp f g := ⟨f.base ≫ g.base, f.move.thenPlace g.move, by
    rw [X.act_thenPlace, ← Category.assoc, f.square, Category.assoc,
      g.square, Category.assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  proj := Square.base
  proj_id _ := rfl
  proj_comp _ _ := rfl

/-- Arrows vertical over an affine are designated for inversion. -/
inductive Vertical : ∀ {a b : X.raw.Test}, (a ⟶ b) → Prop where
| mk {S} {a b : X.Point S} (m : X.Move) (h) :
    @Vertical ⟨S, a⟩ ⟨S, b⟩ (Square.mk (𝟙 S) m h)

end

private abbrev W : MorphismProperty X.raw.Test := fun _ _ f => X.Vertical f

namespace Internal

private theorem inverts : X.W.IsInvertedBy X.raw.baseFunctor := by
  intro a b f hf
  cases hf
  exact inferInstanceAs (IsIso (𝟙 _))

private def base : X.W.Localization ⥤ Aff k :=
  Localization.Construction.lift _ (inverts X)

def Arr {S T} (a : X.Point S) (b : X.Point T) : Type 1 :=
  X.W.Q.obj ⟨_, a⟩ ⟶ X.W.Q.obj ⟨_, b⟩

def ident {S} (a : X.Point S) : Arr X a a := 𝟙 _

def comp {S T U} {a : X.Point S} {b : X.Point T} {c : X.Point U}
    (f : Arr X a b) (g : Arr X b c) : Arr X a c :=
  f ≫ g

def proj {S T} {a : X.Point S} {b : X.Point T}
    (f : Arr X a b) : S ⟶ T := (base X).map f

end Internal

/-- The category fibered in groupoids presented by the chart. -/
@[expose] def model : Display k where
  Obj := X.Point
  Arr := Internal.Arr X
  id := Internal.ident X
  comp := Internal.comp X
  id_comp f := by exact Category.id_comp f
  comp_id f := by exact Category.comp_id f
  assoc f g h := by exact Category.assoc f g h
  proj := Internal.proj X
  proj_id _ := by exact (Internal.base X).map_id _
  proj_comp f g := by exact (Internal.base X).map_comp f g

@[expose] section

variable {X}

/-- Constructor for a chart test from its point. -/
abbrev test {S} (a : S ⟶ X.obj) : X.model.Test :=
  ⟨_, ⟨a⟩⟩

/-- Underlying point. -/
abbrev pt (a : X.model.Test) : a.base ⟶ X.obj :=
  Point.val a.data

/-- The tautological test. -/
abbrev universal (X : Chart κ (Aff k)) : X.model.Test := test (𝟙 X.obj)

end

variable {X}

/-- Regard a chart test in the raw category. -/
abbrev rawOf (a : X.model.Test) : X.raw.Test := ⟨_, a.data⟩

/-- Raw generator. -/
abbrev rawGen (a b : X.model.Test) (p : a.base ⟶ b.base) (m) (h : pt a ≫ X.act m = p ≫ pt b) :
    rawOf a ⟶ rawOf b := Square.mk p m h

variable {a b c : X.model.Test}

/-- The arrow for a commuting square. These arrows and formal inverses
of vertical row arrows generate the presentation. -/
def gen (p : a.base ⟶ b.base) (m : X.Move) (h : pt a ≫ X.act m = p ≫ pt b) :
    a ⟶ b :=
  X.W.Q.map (Square.mk p m h)

theorem gen_id (a : X.model.Test) (h) :
    (gen (𝟙 _) (Placement.refl _) h : a ⟶ a) = 𝟙 a :=
  X.W.Q.map_id ⟨_, a.data⟩

theorem gen_comp (p : a.base ⟶ b.base) (m) (h) (q : b.base ⟶ c.base) (n) (i) :
    (gen p m h : a ⟶ b) ≫ (gen q n i : b ⟶ c) =
    gen (p ≫ q) (m.thenPlace n)
      (by rw [X.act_thenPlace, ← Category.assoc, h, Category.assoc, i, Category.assoc]) :=
  (X.W.Q.map_comp (rawGen a b p m h) (rawGen b c q n i)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem lift_Qmap {D : Type u} [Category.{v} D] (F : X.raw.Test ⥤ D)
    (h : X.W.IsInvertedBy F) {a b : X.raw.Test} (f : a ⟶ b) :
    (Localization.Construction.lift F h).map (X.W.Q.map f) = F.map f := by
  simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    using! Functor.congr_hom (Localization.Construction.fac F h) f

@[simp] theorem base_gen (p : a.base ⟶ b.base) (m) (h) :
    baseMap (gen p m h : a ⟶ b) = p :=
  lift_Qmap X.raw.baseFunctor (Internal.inverts X) (rawGen a b p m h)

/-- Vertical row arrow between tests. -/
@[expose] def vgen {S} {a b : S ⟶ X.obj} (m) (h : a ≫ X.act m = b) :
    test a ⟶ test b :=
  gen (𝟙 S) m h

instance {S} {a b : S ⟶ X.obj} (m) (h : a ≫ X.act m = b) : IsIso (vgen m h) := by
  -- Transport the witness explicitly since `IsIso` has category parameters.
  let f : (⟨_, ⟨a⟩⟩ : X.raw.Test) ⟶ ⟨_, ⟨b⟩⟩ := Square.mk (𝟙 _) m h
  let i := Localization.Construction.wIso f (show X.W f from .mk m h)
  exact ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩

private abbrev back (a : X.W.Localization) : X.model.Test :=
  ⟨_, ((Localization.Construction.objEquiv X.W).symm a).data⟩

set_option backward.isDefEq.respectTransparency false in
/-- Induction on an arrow: generators, inverses for vertical generators, composition. -/
theorem hom_induction
    (P : ∀ a b : X.model.Test, (a ⟶ b) → Prop)
    (hgen : ∀ a b p m h, P a b (gen p m h))
    (hinv : ∀ (S) (a b : S ⟶ X.obj) (m) (h : a ≫ X.act m = b),
      P _ _ (inv (vgen m h)))
    (hcomp : ∀ a b c f g, P a b f → P b c g → P a c (f ≫ g))
    (a b : X.model.Test) (f : a ⟶ b) : P a b f := by
  let Q : MorphismProperty X.W.Localization :=
    fun a b g => P (back a) (back b) g
  let : Q.IsStableUnderComposition :=
    ⟨fun {a b c} => hcomp (back a) (back b) (back c)⟩
  have top : Q = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top Q ?_ ?_
    · intro a b f
      exact hgen ⟨_, a.data⟩ ⟨_, b.data⟩ f.base f.move f.square
    · intro a b f hf
      cases hf with
      | @mk S a b m h =>
        let p := test a.val
        let q := test b.val
        let g : p ⟶ q := vgen m (show a.val ≫ X.act m = b.val from h)
        have hi : P q p (inv g) := hinv S a.val b.val m h
        let i := Localization.Construction.wIso (rawGen p q (𝟙 _) m h)
          (show X.W _ from .mk m h)
        change P q p i.inv
        suffices inv g = (i.inv : q ⟶ p) from this ▸ hi
        apply (cancel_epi g).mp
        rw [IsIso.hom_inv_id]
        exact i.hom_inv_id.symm
  let A := X.W.Q.obj (rawOf a)
  let B := X.W.Q.obj (rawOf b)
  change Q (f : A ⟶ B)
  rw [top]; trivial

section Descend

variable {D : Type u} [Category.{v} D] (F : X.raw.Test ⥤ D)

/-- Condition for a raw functor to descend. -/
abbrev CanDescend : Prop :=
  ∀ ⦃a b⦄ (f : a ⟶ b), X.Vertical f → IsIso (F.map f)

/-- Map on arrows of the descended functor. -/
def descendMap (hF : CanDescend F) (f : a ⟶ b) : F.obj (rawOf a) ⟶ F.obj (rawOf b) :=
  (Localization.Construction.lift F (show X.W.IsInvertedBy F from hF)).map
    (f : X.W.Q.obj (rawOf a) ⟶ X.W.Q.obj (rawOf b))

/-- Descend a raw functor across the localization. -/
@[expose] def descend (hF : CanDescend F) : X.model.Test ⥤ D where
  obj a := F.obj (rawOf a)
  map := descendMap F hF
  map_id a := by
    exact (Localization.Construction.lift F (show X.W.IsInvertedBy F from hF)).map_id
      (X.W.Q.obj (rawOf a))
  map_comp {a b c} f g := by
    exact (Localization.Construction.lift F (show X.W.IsInvertedBy F from hF)).map_comp
      (f : X.W.Q.obj (rawOf a) ⟶ X.W.Q.obj (rawOf b))
      (g : _ ⟶ X.W.Q.obj (rawOf c))

theorem descend_gen (hF : CanDescend F) (p : a.base ⟶ b.base) (m) (h) :
    (descend F hF).map (gen p m h : a ⟶ b) = F.map (rawGen a b p m h) :=
  lift_Qmap F hF _

end Descend


/-- Tautological chart lift. -/
@[expose] def toChart (a : X.model.Test) : a ⟶ X.universal :=
  gen (pt a) (Placement.refl _) (by rw [X.act_refl])

/-- Chart self-map by move. -/
@[expose] def step (X : Chart κ (Aff k)) (m : X.Move) :
    X.universal ⟶ X.universal := gen (X.act m) m rfl

@[simp] theorem base_toChart (a : X.model.Test) :
    baseMap (toChart a) = pt a := base_gen _ _ _

@[simp] theorem base_step (X : Chart κ (Aff k)) (m : X.Move) :
    baseMap (step X m) = X.act m := base_gen _ _ _

@[simp] theorem toChart_universal : toChart X.universal = 𝟙 _ := gen_id ..

theorem gen_toChart (p : a.base ⟶ b.base) (m) (h) :
    (gen p m h : a ⟶ b) ≫ toChart b = toChart a ≫ X.step m := by
  unfold toChart step
  erw [gen_comp, gen_comp]
  congr 1
  exact h.symm

/-- Connected by vertical arrows of the action on chart lifts. -/
abbrev LiftRel (f g : a ⟶ X.universal) : Prop :=
  Relation.EqvGen (fun s t => ∃ m, t = s ≫ X.step m) f g

theorem liftRel_pre (k : b ⟶ a) {f g} (h : LiftRel f g) : LiftRel (k ≫ f) (k ≫ g) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨m, rfl⟩ := h
    exact .rel _ _ ⟨m, (Category.assoc ..).symm⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

theorem toChart_rel (f : a ⟶ b) : LiftRel (toChart a) (f ≫ toChart b) := by
  refine hom_induction (fun a b g => LiftRel (toChart a) (g ≫ toChart b))
    (fun _ _ p m h => .rel _ _ ⟨m, gen_toChart p m h⟩) ?_ ?_ _ _ f
  · intro S a b m h
    apply Relation.EqvGen.symm
    apply Relation.EqvGen.rel
    refine ⟨m, ?_⟩
    have e : vgen m h ≫ toChart (test b) = _ := gen_toChart _ _ _
    rw [Category.assoc, ← e]
    simp
  · intro a b c f g hf hg
    rw [Category.assoc]
    exact .trans _ _ _ hf (liftRel_pre f hg)

theorem connected (f : a ⟶ X.universal) : LiftRel (toChart a) f := by
  simpa using toChart_rel f

end OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart
