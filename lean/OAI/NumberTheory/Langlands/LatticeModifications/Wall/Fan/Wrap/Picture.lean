module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pictorial

/-! # Cotangent quotient on the sail model -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {f : Fan S} (w : f.Wrap)
    (O : Layer S) (h : (1 : ℕ∞) ≤ O.level)

namespace Fan.Wrap

def pictorial : (w.sailModel O h).Pictorial h where
  toOne := ((w.sailModel O h).yacht_one h).map
  sp := (w.sailModel O h).yacht_one_sp_arr h
  Line := w.plumeS O h
  q j := ⟨(QC.pull (w.sailView O h)).map (S.sailQ j),
    fun e z => w.plume_q _ (e.push (w.watches_sail O h).map) z⟩
  sur j := (S.surjective_sailQ j).pull _

lemma pictorial_v {A} (x) (j) (e : ((w.pictorial O h).Line j).val.Frame (A := A) x)
    (i : S.Seat j) :
    (w.pictorial O h).v x j e i =
      e.coeff ((S.sailQ j).app ((w.sailView O h).app x) (Pi.single i 1)) := rfl

end Fan.Wrap
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
