module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AirTail
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Wired
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Cue

/-!
# Matched stamps at bare stations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

namespace Shift

structure Couplet (k : Shift x b y) (F : Face) (m : S.Records) (n : T.Records) (r : ℝ) where
  src : Stamp (x.machine m)
  tgt : Stamp (y.machine n)
  src_mark : src.mark = m.mark F
  tgt_mark : tgt.mark = n.mark F
  src_scale : src.Scaled (m.station U F) 1
  tgt_scale : tgt.Scaled (n.station V F) (1/r)
  cue : (k.projector F m n).Cue src tgt

theorem Air.couplet (h : k.Air p q s F m n r) :
    Nonempty (k.Couplet F m n r) :=
  let a := h.src.choose_spec
  let d := h.tgt.choose_spec
  let ⟨z,x,y⟩ := h.matches_calendar.wired h.ignited.stable.calendar h.rate
    a.scenery a.decks d.scenery d.decks
  ⟨_,_,rfl,rfl,x,y,h.matches_calendar.packet z F⟩

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
