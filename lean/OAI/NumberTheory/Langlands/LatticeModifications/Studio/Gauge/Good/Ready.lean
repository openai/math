module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # The canonical frame -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge

variable {ι : Type} {U : Studio ι} {K : Heart} {L : Lab ι} {m : Seal.Mode}
  (g : U.Gauge L m K)

structure Good : Prop where
  tails : g.Y.Tails
  scales : g.view.Scales 1

variable {g}

lemma Good.ink (h : g.Good) : g.ink.Good 1 :=
  h.tails.toGood.withView h.scales

variable {b : ℕ} [CanvasLaw]

lemma Good.nonempty (h : g.Good) (v : U.Valid L b) : Nonempty g.Chart :=
  v.look_draws m h.ink

def Good.ready (h : g.Good) (v : U.Valid L b) : g.Ready :=
  ⟨h.tails,(h.nonempty v).some⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge

