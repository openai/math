module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Defs

/-! A smaller dataset sufficient to construct a tower link. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing

/-- To construct a tower link, it's enough to specify the window links
along one chain of suffixes (see the extension theorem). -/
structure Grid (S : P.Swing M N) {X : TowerFam M} {x : Tower N}
    (R : X.Lats) (R' : x.Lat) where
  cell (a b) : P.Link ((R.down a).window (R.down b)) ((R'.down a).window (R'.down b))
  resonant (t) {a b c d} (ha : c ≤ a+t) (hb : d ≤ b+t) :
    S.Resonant (cell a b) (cell c d) t

end StagePortal.Swing
end OAI.NumberTheory.ShaFiniteness
