module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PositionSite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
# Positioning a deck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

open CategoryTheory

variable {k l : Type} [Field k] [Field l] (e : Retag k l)
  {R S T : CommAlgCat.{0} k}


variable {G : Type} [Group G] {D : Display l}


/-- Reindex all data of the action along a field relabeling. -/
def deck (S : Deck D G) : Deck (e.site D) G where
  Arr X Y := S.Arr ((e.visit D).obj X) ((e.visit D).obj Y)
  unit f := S.unit ((e.visit D).map f)
  comp := S.comp
  id_comp := S.id_comp
  comp_id := S.comp_id
  assoc := S.assoc
  unit_comp f g := S.unit_comp ((e.visit D).map f) ((e.visit D).map g)
  proj f := e.pull (S.proj f)
  proj_unit f := congrArg e.pull (S.proj_unit ((e.visit D).map f))
  proj_comp f g := congrArg e.pull (S.proj_comp f g)
  tag' := S.tag'
  tag_unit' f := S.tag_unit' ((e.visit D).map f)
  tag_comp' := S.tag_comp'
  injective := fun {_ _ f g} h =>
    S.injective (a₁ := (e.visit D).map f) (a₂ := (e.visit D).map g) h
  lift := S.lift
  move z := e.siteMap (S.move z)
  shift' z X := S.shift' z ((e.visit D).obj X)
  iso' z X := S.iso' z ((e.visit D).obj X)
  tag_shift' z X := S.tag_shift' z ((e.visit D).obj X)
  proj_shift z X := congrArg e.pull (S.proj_shift z ((e.visit D).obj X))
  natural' z _ _ f := S.natural' z ((e.visit D).map f)

/-- Reindexing presents the same action quotient, positioned over k. -/
theorem deck_quot (S : Deck D G) : (e.deck S).quot = e.site S.quot := rfl


theorem deck_refl {D : Display k} (S : Deck D G) : (refl k).deck S = S := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck

variable {k l l' : Type} [Field k] [Field l] [Field l']
    {e : Retag k l} {e' : Retag k l'}
    {D : Display k} {E : Display l} {E' : Display l'}
    {G G' : Type} [Group G] [Group G']
    {S : Deck E G} {S' : Deck E' G'}
    (F : View e D S.quot) (F' : View e' D S'.quot)

def position :
    Alignment F F' ≃
    Alignment (S := e.deck S) (S' := e'.deck S') F.position.view F'.position.view where
  toFun A := ⟨A.motion, A.dial, A.lc, A.natural⟩
  invFun A := ⟨A.motion, A.dial, A.lc, A.natural⟩
  left_inv _ := rfl
  right_inv _ := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck
