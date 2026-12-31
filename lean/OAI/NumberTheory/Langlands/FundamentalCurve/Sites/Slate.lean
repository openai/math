module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.Act.PresentationDeck

/-!
# Equivariance of the upstairs alignment, including coherence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k l l' : Type} [CommRing k] [CommRing l] [CommRing l']
  {D : Display k} {E : Display l} {E' : Display l'}
  {G G' : Type} [Group G] [Group G'] {S : Deck E G} {S' : Deck E' G'}
  {e : Retag k l} {e' : Retag k l'}
  {F : View e D S.quot} {F' : View e' D S'.quot}


namespace Legend
variable {P : Presentation D} (L : Legend P F) (B : P.Act G')
  {X Y : B.deck.quot.Test}

abbrev downObj (X : B.deck.quot.Test) := S.incl.obj (L.obj (B.deck.up X))

def downArrow (f : X ⟶ Y) : L.downObj B X ⟶ L.downObj B Y :=
  L.adj _ ≫ F.map (B.proj.map f) ≫ inv (L.adj _)

/-- Extension of route to the action groupoid: this packages coherence. -/
abbrev down : View e B.deck.quot S.quot where
  data X := (L.downObj B X).data
  map' := L.downArrow B
  id' X := by simp [downArrow]
  comp' f g := by simp [downArrow]
  base' f := by
    simp [downArrow, baseMap_inv]


/-- Compatibility with the square over the original quotient. -/
theorem down_comm (f : X ⟶ Y) :
    (L.down B).map f ≫ L.adj (B.deck.up Y) =
      L.adj (B.deck.up X) ≫ F.map (B.proj.map f) := by
  change L.downArrow B _ ≫ _ = _
  simp [downArrow]

/-- Restriction recovers route. -/
theorem down_incl {X Y : P.site.Test} (f : X ⟶ Y) :
    (L.down B).map (B.deck.incl.map f) =
      S.incl.map (L.route.map f) := by
  change _ = S.incl.map (L.map f)
  rw [Legend.map, Deck.incl_ofTag]
  rfl

variable {L} (ψ : G' → G)

/-- Coherent equivariance. -/
theorem down_tag (h : ∀ g, L.Turns (B.hom g) (ψ g)) (f : X ⟶ Y) :
    S.tag ((L.down B).map f) = ψ (B.deck.tag f) := by
  have t := L.tag (B.matches_tag f)
  replace t : L.index (B.deck.up Y) = _ := t.trans (congrArg _ (h (B.deck.tag f) (B.deck.up X)))
  change S.tag (L.downArrow _ _) = _
  rw [downArrow, Deck.tag_comp, Deck.tag_comp, Deck.tag_inv, adj_tag, adj_tag, t]
  simp [mul_assoc]

end Legend

namespace Deck.Alignment

variable (A : Alignment F F')

/-- Motion action on slates. Route is coherently equivariant by
`turn_source`, `turn_target`, and `Legend.down_tag`. -/
def slateAction : A.slates.Act G where
  hom := A.turnLabel
  one _ x := by
    change A.sway _ _ = _
    exact A.eq (by simp [sway]) (by simp [sway])
  mul _ _ _ x := by
    change A.sway _ _ = A.sway _ (A.sway _ _)
    exact A.eq (by simp [sway,mul_assoc]) (by simp [sway,mul_assoc])

section
variable [IsSite D]

theorem source_equivariant {X Y : A.slateAction.deck.quot.Test} (f : X ⟶ Y) :
    S.tag ((A.source.down A.slateAction).map f) = A.slateAction.deck.tag f :=
  Legend.down_tag A.slateAction id A.turn_source f

theorem target_equivariant {X Y : A.slateAction.deck.quot.Test} (f : X ⟶ Y) :
    S'.tag ((A.target.down A.slateAction).map f) = A.motion (A.slateAction.deck.tag f) :=
  Legend.down_tag A.slateAction A.motion A.turn_target f
end

/-- Translate identification by an inner element (left deck action). -/
def left (g : G') : Alignment F F' where
  motion := A.motion.trans (MulAut.conj g)
  dial X x := A.dial X x * g⁻¹
  lc X := (A.lc X).comp (· * g⁻¹)
  natural f x := by
    change _ * g⁻¹ * (g * A.motion _ * g⁻¹) = _
    simp only [mul_assoc,inv_mul_cancel_left]
    rw [← mul_assoc,A.natural,mul_assoc]

theorem left_motion (g z) :
    (A.left g).motion z = g * A.motion z * g⁻¹ := rfl

end Deck.Alignment
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
