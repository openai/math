module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.Act.PresentationDeck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context.ContextShift

/-!
# Discrete action quotients of stage sites
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k]

namespace Frame

open Context

variable {Z : Type} [Group Z] (F : Frame k Z) (sep : Bool)
variable {G H : Type} [Group G] [Group H] {c d : Context Z}

/-- Act on labels by substitution. -/
abbrev act (φ : G →* End c) : (F.space sep c).Act G where
  hom g := F.subHom sep (φ g)
  one X x := congrArg ULift.up (by rw [φ.map_one]; exact Category.comp_id x.down)
  mul g h X x := congrArg ULift.up (by rw [φ.map_mul]; exact (Category.assoc ..).symm)

/-- Presentation of a discrete action quotient. -/
abbrev deck (φ : G →* End c) : Deck (F.stage sep c) G :=
  (F.act sep φ).deck

/-- Forget label and tag. -/
abbrev deckProj (φ : G →* End c) : DisplayMap (F.deck sep φ).quot F.site :=
  (F.act sep φ).proj

/-- Action quotient for a subgroup acting on the curve. -/
abbrev unaryDeck (ψ : G →* Z) : Deck (F.pow 1) G :=
  F.deck true ((shiftHom (free Z 1)).comp ψ)

theorem deck_move (φ : G →* End c) (g) :
    (F.deck sep φ).move g = F.sub sep (φ g) := rfl


/-- Equivariant substitution. -/
abbrev deckSub (φ : G →* End c) (ψ : H →* End d) (i : G →* H)
    (s : c ⟶ d) (e : ∀ g, (φ g : c ⟶ c) ≫ s = s ≫ ψ (i g)) :
    DisplayMap (F.deck sep φ).quot (F.deck sep ψ).quot :=
  (F.act sep φ).map (F.act sep ψ) i (F.subHom sep s) (by
    intro g X x
    refine congrArg ULift.up ?_
    change (x.down ≫ s) ≫ ψ (i g) = (x.down ≫ φ g) ≫ s
    rw [Category.assoc, Category.assoc, e])

/-- Map between quotients from Y to curve stage. -/
abbrev deckQuot (φ : G →* End c) :
    DisplayMap (F.deck false φ).quot (F.deck true φ).quot :=
  (F.act false φ).map (F.act true φ) (MonoidHom.id _) (F.quotHom c) (fun _ _ _ => rfl)

/-- Map for a homomorphism of acting groups with the same underlying move. -/
abbrev deckMap (φ : G →* End c) (ψ : H →* End c) (i : G →* H)
    (e : ∀ g, φ g = ψ (i g)) :
    DisplayMap (F.deck sep φ).quot (F.deck sep ψ).quot :=
  (F.act sep φ).map (F.act sep ψ) i (Presentation.Hom.id _) (by
    intro g X x
    exact congrArg (fun t : End c => (F.subHom sep t).app X x) (e g).symm)


theorem deckSub_id (φ : G →* End c) :
    F.deckSub sep φ φ (MonoidHom.id _) (𝟙 c) (fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) = DisplayMap.id _ := by
  let A := F.act sep φ
  have h := F.subHom_id sep c
  suffices ∀ (s : (F.space sep c).Hom (F.space sep c)) (_ : s = Presentation.Hom.id _)
      (e), A.map A (MonoidHom.id _) s e = DisplayMap.id _ from
    this _ h _
  rintro s rfl e
  rfl

theorem deckSub_comp {K : Type} [Group K] {c d j : Context Z}
    (φ : G →* End c) (ψ : H →* End d) (τ : K →* End j)
    (i : G →* H) (l : H →* K) (s : c ⟶ d) (t : d ⟶ j)
    (e : ∀ g, (φ g : c ⟶ c) ≫ s = s ≫ ψ (i g))
    (e' : ∀ g, (ψ g : d ⟶ d) ≫ t = t ≫ τ (l g)) :
    F.deckSub sep φ τ (l.comp i) (s ≫ t)
      (fun g => by rw [← Category.assoc, e, Category.assoc, e', Category.assoc]; rfl) =
      (F.deckSub sep φ ψ i s e).comp (F.deckSub sep ψ τ l t e') := by
  suffices ∀ u (_ : u = (F.subHom sep s).comp (F.subHom sep t)) h,
      (F.act sep φ).map (F.act sep τ) (l.comp i) u h =
        (F.deckSub sep φ ψ i s e).comp (F.deckSub sep ψ τ l t e') from
    this _ (F.subHom_comp sep s t) _
  rintro u rfl h
  rfl


/-- Commuting action on the unary quotient, in particular a flow from a time section. -/
abbrev flow (ψ : G →* Z) (σ : H →* Z) (h : ∀ g t, σ t * ψ g = ψ g * σ t) (t : H) :
    DisplayMap (F.unaryDeck ψ).quot (F.unaryDeck ψ).quot :=
  F.deckSub true _ _ (MonoidHom.id _) (shift (free Z 1) (σ t))
    (fun g => congrArg (shift (free Z 1)) (h g t))

theorem flow_one (ψ : G →* Z) (σ : H →* Z) (h : ∀ g t, σ t * ψ g = ψ g * σ t) :
    F.flow ψ σ h 1 = DisplayMap.id _ := by
  let φ := (shiftHom (free Z 1)).comp ψ
  suffices ∀ z (_ : z = (1 : Z)) e, F.deckSub true φ φ (MonoidHom.id _) (shift _ z) e =
      DisplayMap.id _ from this _ σ.map_one _
  rintro z rfl e
  exact F.deckSub_id true φ

theorem flow_mul (ψ : G →* Z) (σ : H →* Z) (h : ∀ g t, σ t * ψ g = ψ g * σ t) (t u : H) :
    F.flow ψ σ h (t * u) = (F.flow ψ σ h u).comp (F.flow ψ σ h t) := by
  let φ := (shiftHom (free Z 1)).comp ψ
  suffices ∀ z (_ : z = σ t * σ u) e,
      F.deckSub true φ φ (MonoidHom.id _) (shift _ z) e = _ from this _ (σ.map_mul t u) _
  rintro z rfl e
  exact F.deckSub_comp true φ φ φ (MonoidHom.id _) (MonoidHom.id _)
    (shift _ (σ u)) (shift _ (σ t)) _ _

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

