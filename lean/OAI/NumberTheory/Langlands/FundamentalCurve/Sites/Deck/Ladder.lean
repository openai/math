module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckVia
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageDeck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.PseudoDeck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense

/-!
# Maps and refinements of deck quotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {G H K J : Type}
  [Group G] [Group H] [Group K] [Group J]


/-- Square for actions, with equivariance encoded by extension to tagged arrows. -/
structure Ladder (S : Deck D G) (T : Deck E H) (φ : G →* H) where
  top : DisplayMap D E
  arr {X Y : S.quot.Test} (f : X ⟶ Y) :
    T.incl.obj (top.obj (S.up X)) ⟶ T.incl.obj (top.obj (S.up Y))
  comp {X Y Z : S.quot.Test} (f : X ⟶ Y) (g : Y ⟶ Z) : arr (f ≫ g) = arr f ≫ arr g
  base {X Y : S.quot.Test} (f : X ⟶ Y) : baseMap (arr f) = baseMap f
  tag {X Y : S.quot.Test} (f : X ⟶ Y) : T.tag (arr f) = φ (S.tag f)
  incl {X Y : D.Test} (f : X ⟶ Y) : arr (S.incl.map f) = T.incl.map (top.map f)

namespace Ladder
variable {S : Deck D G} {T : Deck E H} {φ : G →* H} (a : Ladder S T φ)

abbrev bottom : DisplayMap S.quot T.quot where
  data X := a.top.data (S.up X)
  map' := a.arr
  map_id' X := by
    change a.arr (S.incl.map (𝟙 (S.up X))) = _
    rw [a.incl, DisplayMap.map_id, DisplayMap.map_id]; rfl
  map_comp' := a.comp
  base_map' := a.base


abbrev before {i : K →* G} {X Y : (S.pre i).quot.Test} (f : X ⟶ Y) :
    S.incl.obj ((S.pre i).up X) ⟶ S.incl.obj ((S.pre i).up Y) := f.arr

/-- Restrict actions (e.g., to field subgroups). -/
def pre (i : K →* G) (j : J →* H) (ψ : K →* J) (comm : ∀ x, j (ψ x) = φ (i x)) :
    Ladder (S.pre i) (T.pre j) ψ where
  top := a.top
  arr f := {
    arr := a.arr (before f)
    tag := ψ f.tag
    eq := (a.tag (before f)).trans ((congrArg φ f.eq).trans (comm _).symm) }
  comp f g := Via.ext (a.comp (before f) (before g)) (map_mul ψ _ _)
  base f := a.base (before f)
  tag _ := rfl
  incl f := Via.ext (a.incl f) (map_one ψ)

/-- Factor through the restriction (when group map factors). -/
def lift (j : J →* H) (ψ : G →* J) (comm : ∀ x, j (ψ x) = φ x) :
    Ladder S (T.pre j) ψ where
  top := a.top
  arr f := ⟨a.arr f, ψ (S.tag f), (a.tag _).trans (comm _).symm⟩
  comp f g := Via.ext (a.comp ..) (show ψ (S.tag _) = _ by rw [S.tag_comp,map_mul]; rfl)
  base := a.base
  tag _ := rfl
  incl f := Via.ext (a.incl _) (show ψ (S.tag _) = _ by rw [S.tag_incl,map_one]; rfl)


private theorem represent (X : S.quot.Test) : ∃ x, X = S.incl.obj x := ⟨S.up X,rfl⟩
instance [IsSiteMap a.top] : IsSiteMap a.bottom := by
  refine S.isSiteMap _ (fun f hf cf => ?_)
  change Cartesian (a.arr _)
  rw [a.incl]
  exact T.cartesian_incl (IsSiteMap.cartesian hf cf)

set_option backward.isDefEq.respectTransparency.types false in
/-- Refining upstairs (same action via φ) refines the quotient. -/
theorem dense [IsSite D] [IsSite E] [IsDense a.top] (e : Function.Bijective φ) :
    IsDense a.bottom where
  cover Y := (a.top.hit (T.up Y)).map T.incl (by
    rintro Z f ⟨X,g,h,eq⟩ W r
    refine ⟨S.incl.obj X,r ≫ T.incl.map g, T.incl.map h, ?_⟩
    erw [Category.assoc, ← T.incl.map_comp, eq]; rfl)
  full {X Y} f := by
    obtain ⟨X,rfl⟩ := represent X
    obtain ⟨Y,rfl⟩ := represent Y
    change T.incl.obj (a.top.obj X) ⟶ T.incl.obj (a.top.obj Y) at f
    obtain ⟨m,hm⟩ := e.2 (T.tag f)⁻¹
    let w := S.shift m Y
    let u := T.ofTag (Y := a.top.obj ((S.move m).obj Y)) (f ≫ a.arr w)
      (by erw [T.tag_comp, a.tag w, S.tag_shift, hm, inv_mul_cancel])
    refine (IsDense.full (F := a.top) u).map S.incl ?_
    rintro Z g ⟨h,eq⟩ W r
    refine ⟨r ≫ S.incl.map h ≫ inv w, ?_⟩
    have : IsIso (a.bottom.map w) := inferInstanceAs (IsIso (a.bottom.functor.map w))
    apply (cancel_mono (a.bottom.map w)).mp
    rw [← DisplayMap.map_comp]
    change a.arr .. = (a.arr _ ≫ _) ≫ a.arr w
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      a.comp, a.incl, eq, T.incl.map_comp, ← a.incl, T.incl_ofTag, a.comp]
    simp
  faithful {X Y} f g eq := by
    obtain ⟨X,rfl⟩ := represent X
    obtain ⟨Y,rfl⟩ := represent Y
    change a.arr f = a.arr g at eq
    have e' : S.tag f = S.tag g := e.1 (by rw [← a.tag,← a.tag,eq])
    let w := S.shift (S.tag f)⁻¹ Y
    let u := S.ofTag (f ≫ w) (by simp [w])
    let v := S.ofTag (g ≫ w) (by simp [w,e'])
    have hv : a.top.map u = a.top.map v := by
      apply T.incl_injective
      rw [← a.incl,← a.incl,S.incl_ofTag,S.incl_ofTag,a.comp,a.comp,eq]
    refine (IsDense.faithful u v hv).map S.incl ?_
    intro Z h eq W r
    apply (cancel_mono w).mp
    simp only [Category.assoc]
    have hw := congrArg S.incl.map eq
    rw [S.incl.map_comp,S.incl.map_comp,S.incl_ofTag,S.incl_ofTag] at hw
    rw [hw]

end Ladder

/-!
### Changing groups for the two quotient constructions

Such a ladder top=identity witnesses that the smaller action is indeed
restriction (lift it to the pre-action; then density).
-/

section

variable {C : Type} [SmallCategory C] (P : Pseudo k C) {c : C}
  (φ : G →* End c) (i : H →* G)

/-- Inclusion of subgroup quotient for a pseudofunctor. -/
def pseudoLadder : Ladder (P.deck (φ.comp i)) (P.deck φ) i where
  top := DisplayMap.id _
  arr f := ⟨i f.tag, f.total, f.idx⟩
  comp _ _ := Pseudo.DeckArr.ext (map_mul i _ _) rfl
  base _ := rfl
  tag _ := rfl
  incl _ := Pseudo.DeckArr.ext (map_one i) rfl

end

section

variable {Z : Type} [Group Z] (F : Frame k Z) (sep : Bool) {c : Context Z}
  (φ : G →* End c) (i : H →* G)

/-- Inclusion of subgroup quotient for a Frame. -/
def stageLadder :
    Ladder (F.deck sep (φ.comp i)) (F.deck sep φ) i :=
  let f := F.deckMap sep (φ.comp i) φ i (fun _ => rfl)
  { top := DisplayMap.id _
    arr := f.map
    comp := f.map_comp
    base := f.base_map
    tag := fun _ => rfl
    incl := fun _ => Presentation.Act.Arrow.ext (map_one i) rfl }

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck
