module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FiligreeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Kiosk
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay

/-!
# Port closure
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter

theorem port [DayKit] :
    ∀ᶠ t in daytime, Solo.Port t.W t.d t.r t.c := by
  filter_upwards [ecology, bazaar, oriel, kiosk] with t eco baz say k A
  have h := baz _ A.l
  have good := t.W.good_o _ A.e A.strong A.l
  obtain ⟨o,mv,bond⟩ := say A.out A.l good
  have fuel : Moray.Fuel t.d t.r t.c A.out A.l := {
    oriel := o
    census := h.basic
    glass := h.cutglass _
    sound ok := h.sound ok _
    shows ok _ _ cut accept _ _ align := h.shows ok cut accept align _
  }
  exact {
    warrant := eco.warranty _ A.strong _ _
    ignition := ⟨fuel,(k _ A.strong _ _ _).toKiosk⟩
    lens := {
      bond := bond
      diverges gate v _ _ _ _ berth _ _ _ _ tier live pos :=
        (mv (gate.campaign fuel berth v) tier live pos).1
      point := by
        intro g P _ _ t f j gate v
        obtain ⟨M,hM,s,cut⟩ := gate.valid.admits.coffer v
        refine ⟨M,hM,s,fun m => (s.mint m).slip A.out t, cut, ?_⟩
        intro I U d u berth x b a n tier live pos m
        exact (mv (gate.campaign fuel berth v) tier live pos).2 _ (s.candle cut m)
    }
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Day
