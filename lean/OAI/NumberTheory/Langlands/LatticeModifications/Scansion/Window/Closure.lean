module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window.Setup

import OAI.NumberTheory.Langlands.LatticeModifications.Proximity
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof

/-! # Activation -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion

open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
  (F : Window p k n E)

public lemma Window.quiet : F.Quiet where
  hush a := by
    let t := F.word.length + F.word.length + a + a
    have := J.allValid
    exact Filter.eventually_of_mem (J.isCO_congruence p k n F.σ t).mem_nhds fun g h =>
      F.still_of_sameJet a g ((latSpace.sameJet_point_iff g t _).mpr h)
  box d := J.compact_bounded _

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion
