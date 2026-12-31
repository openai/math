module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AirTail
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Cue
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus

/-!
# Abacus pairs at bare stations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Probe

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}

@[instance_reducible]
def Years.see (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    (a : Abacus (x.machine m) Idle (Line ℚ d)) :
    Rig (x.lot U F m) F.plainHead.eff (Line ℚ d) :=
  ⟨a.stamp.batch, a.ruler.reel, (a.roll ((x.stage U).bill F m)).live⟩

namespace Shift

/-- Abacus pair for a stencil. -/
structure Snapshot (k : Shift x b y) (F : Face) (m : S.Records) (n : T.Records)
    (r : ℝ) (d : σ → ℕ) (t : Stencil σ F) where
  src : Abacus (x.machine m) Idle (Line ℚ d)
  tgt : Abacus (y.machine n) Idle (Line ℚ d)
  left : src.Valid ((x.stage U).bill F m) t 1 (.id _)
  right : tgt.Valid ((y.stage V).bill F n) t (1/r) (.id _)
  cue : (k.projector F m n).Cue src.stamp tgt.stamp
  cut : (k.projector F m n).Cut src.ruler.reel tgt.ruler.reel

namespace Snapshot

variable {t : Stencil σ F} (z : k.Snapshot F m n r d t)

lemma splice (h : k.Air p q s F m n r) :
    Nonempty ((k.projector F m n).Splice (x.see U F m z.src) (y.see V F n z.tgt)) :=
  (Projector.sync z.cue z.cut ..).splice h.plugged.whole

end Snapshot
end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
