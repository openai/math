module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Alights
public import OAI.NumberTheory.Langlands.LatticeModifications.WardenLight
public import OAI.NumberTheory.Langlands.LatticeModifications.FlowsInto.Influx
public import OAI.NumberTheory.Langlands.LatticeModifications.AmbiTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BadgeFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau
import OAI.NumberTheory.Langlands.Plaque.GeoPi

/-!
# Warden to Crown
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Campaign

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

section

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p) (B : Type) [Fintype B] [DecidableEq B]

private lemma price_weight [HaveLocale] :
    (l.setting B).weight (l.trace B) = priceWeight := by
  let := l.action
  let := Plaque.piAction l.J (MGL.AutoSpace S.n F) B
  funext s
  rw [Setting.weight_eq, priceWeight]
  apply congrArg (· / _)
  refine Eq.trans ?_ ((l.geometry_OK.pi B).matches.μ s.S)
  apply l.trace_amount B s.S s.large
  intro d
  rw [LocallyConstant.coe_charFn]
  conv_rhs => rw [← (l.setting B).plaques.diagram_preimage_extend s.large]
  rfl

end

lemma FlowsInto.shines [HaveLocale] {r : Reservoir} {c : Census}
    (u : FlowsInto r c) (h : r.Alights) : c.Shines := by
  apply Census.shines
  intro F _ _ S p l B _ _ g D k hk z fit X
  rw [← price_weight]
  exact h (u.accept hk) _ X

open AG Crewed

lemma Wall.Ordnance.Active.shown {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {A : Ordnance S} {C : Scene S F} {t : unitBall F.K}
    [ChartedAPI R.k] [LinkAPI R.toGround] [ClimateAPI S] [LandAPI S] [AirAPI S]
    [PlateauAPI R] [Deck.LyricTune R]
    (h : A.Active C t) (X : A.Rig) (d) :
    Sticker.Shown (X.M.post X.r t C d) := by
  intro B x
  obtain ⟨_,⟨s⟩⟩ := X.loose
  obtain ⟨m,eq⟩ := (h.contributes X (h.calibrated X) s d).recites
  have e := Deck.LyricTune.carries (PlateauAPI.deck X.nice.toValid)
    (h.play X (h.calibrated X)) m x 0
  rw [eq] at e
  exact e

end OAI.NumberTheory.Langlands.LatticeModifications
