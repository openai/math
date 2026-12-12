module

public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PadicPhases

/-!
# Prescribing a generic phase

Specification for choice of any one of the variable lists of
*p-adic Schanuel* §8, with its ultrafilter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

structure Spur (p : ℕ) [Fact p.Prime] where
  seq : ℕ → ℂ_[p]
  unit (i : ℕ) : ‖seq i‖ = 1
  distinct : Pairwise fun i j => ‖seq i - seq j‖ = 1
  marg : Ultrafilter ℕ
  free : (marg : Filter ℕ) ≤ cofinite

def Fountain.spur {p : ℕ} [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup] (g : Fountain p) (i : ℕ) : Spur p :=
  ⟨g.seq i, g.unit i, g.distinct i, g.marg i, g.marg_free i⟩

variable {p : ℕ} [Fact p.Prime]

/-- Iteration index: the nested lists through slot b−1. -/
def spurUF (s : ℕ → Spur p) (b : ℕ) : Ultrafilter (Fin b → ℕ) :=
  cascade (fun i => (s i).marg) b

def jet (s : ℕ → Spur p) {b : ℕ} (a : Fin b → ℕ) (i : Fin b) : ℂ_[p] := (s i).seq (a i)

/-- Any countable list realized. -/
class Wellspring : Prop where
  spur (p : ℕ) [Fact p.Prime] : Nonempty (Spur p)
  lift {p : ℕ} [Fact p.Prime] (s : ℕ → Spur p) : ∃ _ : PadicSchanuel.LocalWeights.HasFullValueGroup, ∃ g : Fountain p, g.spur = s

lemma wellspring [Wellspring] (p : ℕ) [Fact p.Prime] : ∃ _ : PadicSchanuel.LocalWeights.HasFullValueGroup, Nonempty (Fountain p) :=
  (Wellspring.spur p).elim fun s =>
    (Wellspring.lift (fun _ => s)).imp fun _ ⟨g,_⟩ => ⟨g⟩

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
