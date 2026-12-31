module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary.On

/-!
# The flow lifted to sheet slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open CategoryTheory Sites Apiary Radio Shape

variable {k : Type} [Field k]

variable {D : Clock k} {S : Type} (P : Sheet D.floor S)

abbrev pane : Sheet D.site S := P.pull D.deck.incl

lemma loc_shift (t : Time) (X : D.site.Test) (x) :
    locMap (D.deck.shift t X) x = x := by
  rw [locMap, D.deck.base_shift, spaceMap_id]; rfl

abbrev offset (t) :
    SheetMap (pane P) ((pane P).pull (D.deck.move t)) where
  val X x s := (P.trans (D.deck.shift t X) x)⁻¹ s
  locally X := (locallyDiscrete (P.trans (D.deck.shift t X)).continuous).comp (fun m => ⇑(m⁻¹))
  natural {X Y} f x s := by
    apply (EquivLike.injective (P.trans (D.deck.shift t X) x))
    rw [Shuffle.apply_inv_apply]
    have h := congrArg (fun w => P.trans w x) (D.deck.natural t f)
    rw [P.trans_comp,P.trans_comp,loc_shift,locMap_map] at h
    have e := DFunLike.congr_fun h ((P.trans (D.deck.shift t Y) (locMap f x))⁻¹ s)
    rw [Shuffle.mul_apply,Shuffle.apply_inv_apply] at e
    exact e

abbrev mount : DisplayMap (site (pane P)) (site P) :=
  raise (F := D.deck.incl) (SheetMap.id _)
abbrev advance (t) (X) :
    (mount P).obj X ⟶ (mount P).obj ((raise (offset P t)).obj X) :=
  arr (D.deck.shift t ((down _).obj X)) (fun x => by
    erw [loc_shift t ((down _).obj X)]
    exact (Shuffle.apply_inv_apply _ _).symm)

abbrev chamber : Clock k where
  site := site (pane P)
  prest := inferInstance
  deck := {
    Arr X Y := (mount P).obj X ⟶ (mount P).obj Y
    unit := (mount P).map
    comp f g := f ≫ g
    id_comp f := by rw [DisplayMap.map_id, Category.id_comp]
    comp_id f := by rw [DisplayMap.map_id, Category.comp_id]
    assoc := Category.assoc
    unit_comp := (mount P).map_comp
    proj := baseMap
    proj_unit := (mount P).base_map
    proj_comp := baseMap_comp
    tag' f := D.deck.tag ((down P).map f)
    tag_unit' f := D.deck.tag_incl ((down _).map f)
    tag_comp' f g := D.deck.tag_comp ((down P).map f) ((down P).map g)
    injective h := (pane P).slices.hom_ext (D.deck.incl_injective (congrArg (down P).map h))
    lift {X Y} f hf := by
      let g : (down _).obj X ⟶ (down _).obj Y := D.deck.ofTag _ hf
      have eg : D.deck.incl.map g = (down P).map f := D.deck.incl_ofTag _ _
      refine ⟨arr g (fun x => ?_),P.slices.hom_ext eg⟩
      rw [← locMap_map D.deck.incl]
      change _ = P.trans (D.deck.incl.map g) x _
      erw [eg]
      exact carried f x
    move t := raise (offset P t)
    shift' := advance P
    iso' t X := by
      rw [DisplayMap.map_id,DisplayMap.map_id]
      exact ((IsPrest.cartesian _).isIso (by
        change IsIso (baseMap (D.deck.shift t ((down _).obj X)))
        rw [Deck.base_shift]
        exact inferInstanceAs (IsIso (𝟙 _)))).1
    tag_shift' t X := D.deck.tag_shift t ((down _).obj X)
    proj_shift t X := D.deck.base_shift t ((down _).obj X)
    natural' t _ _ f := P.slices.hom_ext (D.deck.natural t ((down _).map f)) }

/-- Read floor test and arrow as the same data, on slices. -/
abbrev decode : DisplayMap (chamber P).floor (site P) where
  data X := (mount P).data ((chamber P).deck.up X)
  map' f := f
  map_id' _ := (mount P).map_id _
  map_comp' _ _ := rfl
  base_map' _ := rfl

variable {P} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Lift a bundle on the time quotient of the slices.
Indeed the arrows in the floor are literally those in the slices of the floor. -/
abbrev globe (B : SheetBundle P ι) : TransLaw (chamber P).floor (FrameGL ι) :=
  (onSite B).pull (decode P)

theorem shell (B : SheetBundle P ι) :
    (globe B).pull (chamber P).deck.incl = onSite (B.pull D.deck.incl) := by
  have ext (V W : TransLaw (chamber P).site (FrameGL ι))
      (e : @V.trans = @W.trans) : V = W := by cases V; cases W; cases e; rfl
  apply ext
  funext X Y f
  apply ContinuousMap.ext
  intro x
  change B.mat ((down P).map ((mount P).map f)) x
    (leaf Y (locMap ((mount P).map f) x)) = _
  rw [locMap_map]; rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst
