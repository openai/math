module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageDeck

/-!
# Quotient by the time direction

Uses a subgroup of the form time × K. Stage sites as usual; the action and
the full and partial quotients, and the map between quotients, are from
`StageDeck` and thus over the ambient test site (with tags forgotten by
the projection to the ambient site).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites
open CategoryTheory

variable {k : Type} [CommRing k]

namespace Frame
open Context
variable {Z T K : Type} [Group Z] [Group T] [Group K] (F : Frame k Z)
  (ψ : T × K →* Z)

abbrev partialCover : Deck (F.pow 1) K :=
  F.unaryDeck (ψ.comp (MonoidHom.inr T K))

/-- Flow on partial quotient by time section. -/
abbrev running (t : T) :
    DisplayMap (F.partialCover ψ).quot (F.partialCover ψ).quot :=
  F.flow _ (ψ.comp (MonoidHom.inl T K)) (by
    intro g t
    simp [← map_mul]) t

/-- Pass from partial to full quotient. -/
abbrev toFullQuot :
    DisplayMap (F.partialCover ψ).quot (F.unaryDeck ψ).quot :=
  F.deckMap true _ _ (MonoidHom.inr T K) (fun _ => rfl)

theorem tag_toFullQuot {X Y} (f : X ⟶ Y) :
    (F.unaryDeck ψ).tag ((F.toFullQuot ψ).map f) =
      (1, (F.partialCover ψ).tag f) := rfl

variable {H : Type} [Group H]
abbrev unaryAct (φ : H →* Z) :=
  F.act true ((shiftHom (free Z 1)).comp φ)

/-- Quotient by time after partial quotient; display definitionally equal
to full quotient. Uses the action by the time section. -/
def runDeck : Deck (F.partialCover ψ).quot T where
  Arr X Y := (F.toFullQuot ψ).obj X ⟶ (F.toFullQuot ψ).obj Y
  unit := (F.toFullQuot ψ).map
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  unit_comp := (F.toFullQuot ψ).map_comp
  proj := baseMap
  proj_unit := (F.toFullQuot ψ).base_map
  proj_comp := baseMap_comp
  tag' f := ((F.unaryDeck ψ).tag f).1
  tag_unit' _ := rfl
  tag_comp' _ _ := rfl
  injective e :=
    (F.unaryAct (ψ.comp (MonoidHom.inr ..))).hom_ext
      (congrArg (fun f => ((F.unaryDeck ψ).tag f).2) e)
      (congrArg (F.unaryAct ψ).proj.map e)
  lift f e := by
    let A := F.unaryAct (ψ.comp (MonoidHom.inr ..))
    let x := (F.unaryDeck ψ).tag f
    have h : x = (1, x.2) := Prod.ext e rfl
    refine ⟨A.arr x.2 ((F.unaryAct ψ).proj.map f) ?_, (F.unaryAct ψ).hom_ext h.symm rfl⟩
    have H := (F.unaryAct ψ).matches_tag f
    rw [show (F.unaryAct ψ).deck.tag f = _ from h] at H
    exact H
  move := F.running ψ
  shift' t X := (F.unaryDeck ψ).shift (t,1) ((F.partialCover ψ).up X)
  iso' t X := (F.unaryDeck ψ).iso' (t, 1) ((F.partialCover ψ).up X)
  tag_shift' _ _ := rfl
  proj_shift t X := (F.unaryDeck ψ).proj_shift (t,1) ((F.partialCover ψ).up X)
  natural' t X Y f := by
    apply (F.unaryAct ψ).hom_ext
    · exact Prod.ext ((mul_one _).trans (one_mul _).symm)
        ((one_mul _).trans (mul_one _).symm)
    · let g := (F.unaryAct (ψ.comp (MonoidHom.inr ..))).proj.map f
      exact (Category.comp_id g).trans (Category.id_comp g).symm

abbrev partialAct :=
  F.unaryAct (ψ.comp (MonoidHom.inr T K))

/-- A return for the flow on the partial quotient, over the same ambient test.
As with inertia in general this is at the presentation level (on split tests
all covers split, so no further stackification is needed). -/
def RunningReturn (X : (F.partialCover ψ).quot.Test) (t : T) : Prop :=
  ∃ f : (F.running ψ t).obj X ⟶ X, (F.partialAct ψ).proj.map f = 𝟙 _

/-- Flow laws. -/
structure Running : Prop where
  one : F.running ψ 1 = DisplayMap.id _
  mul (t u) : F.running ψ (t*u) = (F.running ψ u).comp (F.running ψ t)
  quotient : (F.runDeck ψ).quot = (F.unaryDeck ψ).quot
  runDeck_move : (F.runDeck ψ).move = F.running ψ
  return_iff (X t) : F.RunningReturn ψ X t ↔
    ∃ f : (F.toFullQuot ψ).obj X ⟶ (F.toFullQuot ψ).obj X,
      (F.unaryAct ψ).proj.map f = 𝟙 _ ∧ ((F.unaryDeck ψ).tag f).1 = t

set_option backward.isDefEq.respectTransparency.types false in
theorem running_laws : F.Running ψ where
  one := F.flow_one ..
  mul _ _ := F.flow_mul ..
  quotient := rfl
  runDeck_move := rfl
  return_iff X t := by
    let D := F.runDeck ψ
    have base (f : (D.move t).obj X ⟶ X) :
        (F.unaryAct ψ).proj.map (X := (F.toFullQuot ψ).obj X) (Y := (F.toFullQuot ψ).obj X)
          (D.shift t X ≫ D.incl.map f) = (F.partialAct ψ).proj.map f :=
      Category.id_comp _
    constructor
    · rintro ⟨f,h⟩
      refine ⟨D.shift t X ≫ D.incl.map f, (base f).trans h, ?_⟩
      change D.tag (D.shift t X ≫ D.incl.map f) = _
      simp
    · rintro ⟨f,hf,tg⟩
      obtain ⟨g,hg⟩ := D.factor (X := X) (Y := X) t f tg
      subst f
      exact ⟨g,(base g).symm.trans hf⟩

end Frame
namespace Presentation.Act
variable {D : Display k} {P : Presentation D} {G : Type} [Group G]
  (A : P.Act G) {X Y : A.deck.quot.Test}

theorem isIso_of_proj (f : X ⟶ Y) (h : IsIso (A.proj.map f)) : IsIso f := by
  apply Cartesian.isIso
  · obtain ⟨t,ht⟩ : ∃ t, A.deck.tag f = t := ⟨_,rfl⟩
    obtain ⟨g,e⟩ := A.deck.factor (X := A.deck.up X) (Y := A.deck.up Y) t f ht
    rw [e] at h ⊢
    change IsIso (𝟙 _ ≫ P.proj.map g) at h
    rw [Category.id_comp] at h
    exact (Cartesian.of_iso (A.deck.shift t _)).comp (A.deck.cartesian_incl ((P.cartesian_iff _).mpr
      (Cartesian.of_iso (P.proj.map g))))
  · change IsIso (baseMap (A.proj.map f))
    infer_instance

end Presentation.Act
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
