module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResidueField


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

/-- Cascade on coordinates [0,n), first coordinate **outermost**. -/
def cascade (f : ℕ → Ultrafilter ℕ) : (n : ℕ) → Ultrafilter (Fin n → ℕ)
  | 0 => pure Fin.elim0
  | n+1 => (cascade f n).bind fun a ↦ (f n).map fun b ↦ Fin.snoc a b

structure Fountain (p : ℕ) [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup] where
  ultra : Ultrafilter ℕ
  deluge : PeriodBounds.LocalUltralimit p ultra
  phase : ℕ → ℂ
  norm : ∀ i, ν (phase i) = 1
  seq : ℕ → ℕ → ℂ_[p]
  unit : ∀ i b, ‖seq i b‖ = 1
  distinct : ∀ i, Pairwise fun b c ↦ ‖seq i b - seq i c‖ = 1
  slot : ℕ → ℕ → ℕ
  carries : ∀ i, deluge.R (phase i) (seq i ∘ slot i)
  marg : ℕ → Ultrafilter ℕ
  marg_free : ∀ i, (marg i : Filter ℕ) ≤ cofinite
  fubini : ∀ n, ultra.map (fun b (i : Fin n) ↦ slot i b) = cascade marg n

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
