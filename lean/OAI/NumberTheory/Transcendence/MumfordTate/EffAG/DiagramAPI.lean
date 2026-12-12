module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SchemeAPI

/-! # Basic effective algebraic geometry, including diagrams

We provide rules for `eff` to work with finite diagrams. `AGBasic`
collects the interfaces of the basic API.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

namespace DiagramEff

instance frameFunctorMk {J R : Type} [SmallCategory J] [CommRing R]
    (X : J → SchFT R) (map) (h) (h') (j : J) [fr : AGFrame (X j)] :
    AGFrame ((CategoryTheory.Functor.mk X map h h').obj j) := fr

/-! ## Basic constructors -/

local macro "CTX " J:ident ppSpace R:ident ", " t:term : term =>
  `(ALL ($J:ident : Type) [SmallCategory $J] [ERep $J] [∀ i j : $J, ERep (i ⟶ j)]
        ($R:ident : Type) [CommRing $R] [ERep $R], $t)

@[effect] lemma display :
    Can (CTX J R, EDIAG J R F, getE (displayDiagram F)) := by
  eff_intro _ _ _ _ _ _ _ _ _ h
  eff_apply h

@[effect] lemma mk :
    Can (CTX J R, EDIAG J R F, getE (DDiagram.mk F)) := by
  eff_intro _ _ _ _ _ _ _ _ _ h
  eff_apply h

@[effect] lemma obj :
    Can (CTX J R, INPUT F : DDiagram J R, diagramData F.obj) := by
  eff_intro _ _ _ _ _ _ _ (F, h)
  eff_apply h

@[effect] lemma mkData :
    Can (CTX J R,
      ALL (X : J → SchFT R) [∀ j, AGFrame (X j)]
          (f : ∀ {i j : J}, (i ⟶ j) → (X i ⟶ X j)),
        ALL h h',
          (INPUT j, schemeData (X j)) ⟶ₑ
          (INPUT (i j : J) (g : i ⟶ j), getE (f g)) ⟶ₑ
          diagramData (CategoryTheory.Functor.mk X (@f) h h')) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ a b
  eff_split
  · eff_apply a
  · eff_apply b

@[effect] lemma const :
    Can (CTX J R, ESCH R X, diagramData ((Functor.const J).obj X)) := by
  eff_intro _ _ _ _ _ _ _ X _ _
  eff_split
  · eff_intro _
    eff_change schemeData X
    eff
  · eff_intro _ _ _
    eff_change getE (𝟙 X)
    eff

@[effect] lemma const_map :
    Can (CTX J R, ALL (X Y : SchFT R) [AGFrame X] [AGFrame Y],
      INPUT f : X ⟶ Y, getE ((Functor.const J).map f)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ (f, h) _
  eff_apply h

/-! ## Precomposition -/

@[effect] lemma precomp :
    Can (ERING R, ECAT J K, INPUT u : J ⥤ K,
      EDIAG K R F, diagramData (u ⋙ F)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u F _ _
  eff_split
  · eff_intro i
    eff_change schemeData (F.obj (u.obj i))
    eff
  · eff_intro _ _ f
    eff_change getE (F.map (u.map f))
    eff

@[effect] lemma whiskerLeft :
    Can (ERING R, ECAT J K, INPUT u : J ⥤ K,
      EDIAG K R F G, INPUT η : F ⟶ G,
        getE (Functor.whiskerLeft u η)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u _ _ _ _ _ _ η i
  eff_change getE (η.app (u.obj i))
  eff

@[effect] lemma whiskerRight :
    Can (ERING R, ECAT J K,
      INPUT u v : J ⥤ K, INPUT η : u ⟶ v,
        EDIAG K R F, getE (Functor.whiskerRight η F)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u v η F _ _ i
  eff_change getE (F.map (η.app i))
  eff

/-! ## Products -/

@[effect] lemma pair [SchAPI] :
    Can (ERING R, ECAT J, EDIAG J R F G,
      diagramData (F.prod' G ⋙ prodFunctor _)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ F _ _ G _ _
  eff_split
  · eff_intro i
    eff_change schemeData ((F.obj i).prod (G.obj i))
    eff
  · eff_intro _ _ f
    eff_change getE (prodMap (F.map f) (G.map f))
    eff

@[effect] lemma prod [SchAPI] :
    Can (ERING R, ECAT J K, EDIAG J R F, EDIAG K R G,
      diagramData (F.prod G ⋙ prodFunctor _)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F _ _ G _ _
  eff_split
  · eff_intro (p, hp)
    eff_change getE p.1 ∧ₑ getE p.2 at hp
    eff_change schemeData ((F.obj p.1).prod (G.obj p.2))
    eff
  · eff_intro (p, hp) (q, hq) (f, hf)
    eff_change getE p.1 ∧ₑ getE p.2 at hp
    eff_change getE q.1 ∧ₑ getE q.2 at hq
    eff_change getE f.1 ∧ₑ getE f.2 at hf
    eff_change getE (prodMap (F.map f.1) (G.map f.2))
    eff

/-! ## Base change -/

@[effect] lemma bc [SchAPI] :
    Can (ERING R S, ECAT J, EDIAG J R F, INPUT u : Sp S ⟶ Sp R,
      diagramData (F ⋙ baseChangeFunctor u)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F _ _ u
  eff_split
  · eff_intro j
    eff_change schemeData ((F.obj j).baseChange u)
    eff
  · eff_intro _ _ f
    eff_change getE ((F.map f).baseChange u)
    eff

@[effect] lemma bc_map [SchAPI] :
    Can (ERING R S, ECAT J, EDIAG J R F G,
      INPUT (u : Sp S ⟶ Sp R) (η : F ⟶ G),
        getE (Functor.whiskerRight η (baseChangeFunctor u))) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u η i
  eff_change getE ((η.app i).baseChange u)
  eff

local macro "CART " J:ident ppSpace R:ident ppSpace S:ident ppSpace
    F:ident ppSpace G:ident ", " t:term : term =>
  `(ALL ($J:ident : Type) [SmallCategory $J] [ERep $J]
        ($R:ident $S:ident : Type) [CommRing $R] [CommRing $S] [ERep $R]
        ($F:ident : $J ⥤ SchFT $R) [∀ i, AGFrame (Functor.obj $F i)]
        ($G:ident : $J ⥤ SchFT $S) [∀ i, AGFrame (Functor.obj $G i)], $t)

@[effect] lemma cartApp :
    Can (CART J R S F G, ALL u : Sp R ⟶ Sp S,
      INPUT a : CartNat u F G, getE a.app) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ (a, h)
  eff_apply h

@[effect] lemma cartMk :
    Can (CART J R S F G, ALL u : Sp R ⟶ Sp S,
      INPUT app, ALL h, getE (CartNat.mk app h : CartNat u F G)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ (app, ha) _
  eff_apply ha

@[effect] lemma cartCast :
    Can (CART J R S F G, ALL u v : Sp R ⟶ Sp S,
      INPUT a : CartNat u F G, ALL h : u = v, getE (a.cast h)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a, ha) _
  eff_apply ha

@[effect] lemma cartId :
    Can (CTX J R, EDIAG J R F, getE (CartNat.id F)) := by
  unfold CartNat.id
  eff

variable [SchAPI]

@[effect] lemma cart :
    Can (ERING R S, ECAT J, EDIAG J R F,
      INPUT u : Sp S ⟶ Sp R, getE (cartNat F u)) := by
  unfold cartNat
  eff (full)

@[effect] lemma cartComp :
    Can (ERING R S T, ECAT J, EDIAG J R F, EDIAG J S G, EDIAG J T H,
      INPUT (u : Sp R ⟶ Sp S) (v : Sp S ⟶ Sp T)
            (a : CartNat u F G) (b : CartNat v G H), getE (a.comp b)) := by
  unfold CartNat.comp
  eff

@[effect] lemma cartLift :
    Can (ERING R S, ECAT J, EDIAG J R F F', EDIAG J S G G',
      INPUT (u : Sp R ⟶ Sp S) (a : CartNat u F G) (b : CartNat u F' G') (h : G ⟶ G'),
        getE (a.liftMap b h)) := by
  unfold CartNat.liftMap
  eff

@[effect] lemma cartIso :
    Can (ERING R S, ECAT J, EDIAG J R F F', EDIAG J S G,
      INPUT (u : Sp R ⟶ Sp S) (a : CartNat u F G) (b : CartNat u F' G),
        getE (a.iso b)) := by
  unfold CartNat.iso
  eff

end DiagramEff

lemma DDiagram.surj {J R : Type} [SmallCategory J] [CommRing R] [IsNoetherianRing R]
    (F : J ⥤ SchFT R) : ∃ G : DDiagram J R, G.obj = F := by
  let : ∀ j, AGFrame (F.obj j) := fun _ => Classical.ofNonempty
  exact ⟨displayDiagram F, rfl⟩

/-- Basic effective algebraic geometry. -/
class AGBasic : Prop where
  cat : CatAPI
  sch : SchAPI
  diagrams : Can (ERING R, ECAT J, enumerate (DDiagram J R))
  cartNat : Can (ERING R S, ECAT J, EDIAG J R F, EDIAG J S G, INPUT u : Sp R ⟶ Sp S,
    enumerate (CartNat u F G) ∧ₑ semiEqE (CartNat u F G))

attribute [instance] AGBasic.cat AGBasic.sch
attribute [effect] AGBasic.diagrams AGBasic.cartNat

end OAI.NumberTheory.Transcendence.Effective
