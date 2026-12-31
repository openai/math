module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Aquifer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau

/-!
# Issue epochs
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Aquifer
open Filter

lemma Valid.neBot [∀ R, ArmAPI R] [∀ R, BodyAPI R] [∀ R, PlateauAPI R]
    {q : Aquifer} (h : q.Valid) : q.full.NeBot := by
  have kit {R : Roster} (S : Shape R) :
      ∃ m, ∀ A : Ordnance S, m ≤ A.floor → A.Armed ∧ A.Body ∧ q.Supplies A :=
    Shape.eventually_ordHigh.mp ((ArmAPI.armed S).and ((BodyAPI.body S).and (h S)))
  let n : Threshold := fun S => (kit S).choose
  let r : Reservoir :=
    { min := n
      accept := fun {_ S A} ν e =>
        S.RankOne ∧ n S ≤ A.floor ∧ A.D.Average ν ∧ q.claim ν e.ledger }
  apply full_neBot r
  exact {
    issue := fun {_ S} A ν h1 hl havg => by
      obtain ⟨ha,hb,hs⟩ := (kit S).choose_spec _ hl
      obtain ⟨L,hL,hp,hg⟩ := hs h1 _ havg
      let e : A.Epoch :=
        { armed := ha
          body := hb
          ledger := L
          paid := hp
          gross := hg
          cal := Ordnance.Active.calibrated
          unique := fun ht X => X.nice.toValid.arrives X.r ht }
      exact ⟨e,h1,hl,havg,hL⟩
    one := fun h => h.1
    high := fun h => h.2.1
    average := fun h => h.2.2.1
    takes := fun h => h.2.2.2
    gives := fun a b c d => ⟨a,b,c,d⟩ }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Aquifer
