/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Square.Yard.StageOps
public import OAI.NumberTheory.RankCircuits.Square.Modify.Defs
public import OAI.NumberTheory.EllipticRank.QBar.Rebate
public import OAI.NumberTheory.RankCircuits.Rectangle.Port

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {z : Station} {X Y Z : z.C.Obj} {X' Y' Z' : HPrime → z.H.Obj}
  {p : HPrime}

namespace Yard

/-- Courtyard data. One wire presents the cold space and its
double-bar hot specialisations; endpoints of its intervals match
under reduction. -/
structure Back (z : Station) (X : z.C.Obj) (X' : HPrime → z.H.Obj) where
  wire : z.sigX.Wire
  cold : Stage wire X
  hot : ∀ p, Stage wire (X' p)
  legal_out : Legal X'
  legal_hot' : Legal hot
  good : cold.Good
  good_hot {p : HPrime} : z.Has p → (hot p).Good
  size : z.r.Mod X.dim
  cost : z.r.Mod (z.height (cold.pull ⊥))
  flat : z.height (cold.pull ⊤) = 0
  bot {p : HPrime} : z.Has p → z.red₂ p (cold.pull ⊥) = (hot p).pull ⊥
  top {p : HPrime} : z.Has p → z.red₂ p (cold.pull ⊤) = (hot p).pull ⊤

namespace Back

abbrev space (z : Station) :=
  (lawSpace z.sigX.Wire).prod ((Stage.space z.C).prod
    ((lawSpace HPrime).hom (Stage.space z.H)))

instance : Law (Back z X X') (space z) :=
  Law.pull (β := Σ w, Stage w X × (∀ p, Stage w (X' p))) (fun a => ⟨a.wire,a.cold,a.hot⟩)

instance : AllLegal (Back z X X') :=
  ⟨fun a I => ⟨legal_all a.wire I, legal_all a.cold I, a.legal_hot' I⟩⟩

@[legal] theorem legal_mk : Legal (@mk z) := by
  legal_intro I X hX X' hX' w hw c hc t ht l hl m hm g hg k hk s hs b hb f hf e he d hd
  exact ⟨hw,hc,ht⟩

@[legal] theorem legal_wire : Legal (@wire z) := by
  legal_intro I X hX X' hX' a ha
  exact ha.1
@[legal] theorem legal_cold : Legal (@cold z) := by
  legal_intro I X hX X' hX' a ha
  exact ha.2.1
@[legal] theorem legal_hot : Legal (@hot z) := by
  legal_intro I X hX X' hX' a ha
  exact ha.2.2

variable (a : Back z X X') (b : Back z Y Y')

theorem height_prod {A B} (U : z.C.Zone A) (V : z.C.Zone B) :
    z.height (U.prod V) = z.height U + z.height V :=
  z.Q.ht_prod ..

theorem red_prod {A B} (U : z.C.Zone A) (V : z.C.Zone B) :
    z.red₂ p (U.prod V) = (z.red₂ p U).prod (z.red₂ p V) :=
  z.Q.red_prod ..

abbrev prod : Back z (X ×ₕ Y) (fun p => X' p ×ₕ Y' p) where
  wire := Knobs.prod a.wire b.wire
  cold := a.cold.prod b.cold
  hot p := (a.hot p).prod (b.hot p)
  legal_out := by
    have : Legal X' := a.legal_out
    have : Legal Y' := b.legal_out
    legal
  legal_hot' := by
    have : Legal X' := a.legal_out
    have : Legal Y' := b.legal_out
    legal
  good := a.good.prod b.good
  good_hot hp := (a.good_hot hp).prod (b.good_hot hp)
  size := by rw [dim_prod]; rtrop [a.size,b.size]
  cost := by rw [Stage.prod_bot,height_prod]; rtrop [a.cost,b.cost]
  flat := by rw [Stage.prod_top,height_prod,a.flat,b.flat,add_zero]
  bot hp := by rw [Stage.prod_bot,Stage.prod_bot,red_prod,a.bot hp,b.bot hp]
  top hp := by rw [Stage.prod_top,Stage.prod_top,red_prod,a.top hp,b.top hp]

def mark' (U : X.Sub) := z.height (a.cold.pull ⊥) - z.height (a.cold.pull U)
def red' (p : HPrime) (U : X.Sub) := (a.hot p).send (z.red₂ p (a.cold.pull U))

@[legal] theorem legal_prod : Legal (@prod z) := by unfold prod; legal
@[legal] theorem legal_mark' : Legal (@mark' z) := by unfold mark'; legal
@[legal] theorem legal_red' : Legal (@red' z) := by unfold red'; legal

structure Lifts (F : z.sigX.Arr a.wire b.wire) (f : X ⟶ₕ Y)
    (f' : ∀ p, X' p ⟶ₕ Y' p) : Prop where
  cold : a.cold.Maps b.cold F f
  hot {p : HPrime} : z.Has p → (a.hot p).Maps (b.hot p) F (f' p)

end Back
end Yard

open Yard

attribute [rich_unfold] Stage.pull Stage.send

def Station.yard (z : Station) : Curve z.C z.H z.roof.double where
  Bundle := Back z
  space := Back.space z
  mark' := Back.mark'
  red' := Back.red'
  prod' := Back.prod
  Arrow' a b f f' := ∃ F, a.Lifts b F f f'
  legal_hot' := Back.legal_out
  legal_prod' := Back.legal_prod
  legal_mark' := Back.legal_mark'
  legal_red' := Back.legal_red'
  fertile := inferInstance
  warm := inferInstance
  reward_mark' := by unfold Back.mark'; rich
  rich_red' := by unfold Back.red'; rich

namespace Yard.Back

variable (a : Back z X X') (b : Back z Y Y')

def label : z.yard.Bundle X X' := a

@[legal] theorem legal_label : Legal (@label z) := by
  legal_intro I X hX X' hX' a ha
  exact ha

theorem prod_label : (a.label ×ᵥ b.label) = (a.prod b).label := rfl

theorem mark (U : X.Sub) :
    a.label.mark U = z.height (a.cold.pull ⊥) - z.height (a.cold.pull U) := rfl

theorem red (U : X.Sub) :
    a.label.red p U = (a.hot p).send (z.red₂ p (a.cold.pull U)) := rfl

variable {a b}

theorem arrow {f f'} : a.label.Arrow b.label f f' ↔ ∃ F, a.Lifts b F f f' := Iff.rfl

theorem Lifts.arrow {F f f'} (h : a.Lifts b F f f') : a.label.Arrow b.label f f' := ⟨_,h⟩

@[elab_as_elim] theorem ind {motive : z.yard.Bundle X X' → Prop}
    (label : ∀ a : Back z X X', motive a.label) (a : z.yard.Bundle X X') : motive a := label a

end Yard.Back
end OAI.NumberTheory.RankCircuits.Square
