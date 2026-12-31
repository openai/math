module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Melody
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Drift

/-!
# Drifting crest and its two-stage law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory AG Space Shape Filter
open scoped Ultra

namespace Deck

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {O : Layer S} {σ : Type} {Y : Deck O σ} {W : Setting R} {r : Reading W O}
  {ct : Y.Activation r C}
  {D : CFF.FunctionField R.k} {T : Finset D.Places}
  {b : BG Y.special D T} {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ}
  {I : Type} {Δ : UFrame I}

structure Chart.Arc.Mate (x : j.Arc ct U δ) (z : x.Spot) (f : C.Framed) : Prop where
  strings : f.strings = x.path.strings z
  agrees : (Scene.Tune.ofFramed f).mer.Agrees
    (b.backdrop.localTune (x.Γ.branch z)).mer (δ/2)

/-- The crest given by a vector transformation. -/
def Drift.crest (ct : Y.Activation r C) (d : Y.Drift) : Y.Crest ct where
  friend x z _ f v := x.Mate z f ∧ x.Wind z f v d

/-- Mist seam problem, with actual family of frame changes. -/
def Chart.Slide.Seamed (s : j.Slide ct Δ U δ) (P : TwoStage F Δ)
    (g : s.Route) (f : I → C.Framed) : Prop :=
  ∃ (a : I → S.dresser O.level F.osc.bar) (A : S.dresser O.level P.AW),
    (∀ᶠ i in Δ.f, (s.x i).Dressed (s.z i) (f i) (a i) ∧
      (f i).pilot.badge = (b.center (s.β i).w).badge) ∧
    A.src = S.inputs.map P.stdW ct.q ∧
    Δ.Rep ((S.dresser O.level).map P.wH A) a ∧
    Actor.map P.wκ A.actor = (Actor.map P.wκ (g.seam P)).lower le_top

end Deck

class SeamLaw : Prop where
  seamed {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
    {O : Layer S} {σ : Type} {Y : Deck O σ} {W : Setting R} {r : Reading W O}
    {ct : Y.Activation r C}
    {D : CFF.FunctionField R.k} {T : Finset D.Places}
    {b : BG Y.special D T} {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ}
    {I : Type} {Δ : UFrame I}
    (s : j.Slide ct Δ U δ) (P : TwoStage F Δ) (g : s.Route) (f : I → C.Framed) :
    (∀ᶠ i in Δ.f, (s.x i).Mate (s.z i) (f i)) → s.Seamed P g f

/-- Correctness criterion. -/
class WesterlyLaw : Prop where
  correct {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
    {O : Layer S} {σ : Type} {Y : Deck O σ} {W : Setting R} {r : Reading W O}
    {ct : Y.Activation r C}
    {J : Y.Spar} {d : Y.Drift} :
    Y.Valid → d.Loft ct J → (d.crest ct).Correct J

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
