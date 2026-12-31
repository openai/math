module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Unbent

/-!
# Bare depot law from the bell
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab
variable [DayLaw] [CastLaw] [CanvasLaw] [BookLaw] [Price.InitialAPI]
variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {c : Seal.Mode}

theorem service (b : Bell K c) (r : RecordLaw K c) : BareService K c where
  toBasicLaw := b.basic
  toEchoLaw := Drift.echoLaw ⟨b,r.echo⟩
  toScanLaw := b.listen r
  emits := b.emits
  replayed := r.echo
  sampled h := (r.recorded h).sampled

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
