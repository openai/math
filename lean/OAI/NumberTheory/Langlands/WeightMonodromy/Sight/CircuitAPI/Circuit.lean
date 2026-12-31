module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe
public import OAI.ArithmeticGeometry.Langlands.Adic.Drift.Trial.TrialTest
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Permute
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rated

/-!
# Analytic-probe motion and finite partitions
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN Thread MT ArithmeticGeometry.Langlands.Adic

class CircuitAPI : Prop where
  partition {p : ℕ} [Fact p.Prime] [Env] {d : Drift p} (q : d.Trial)
    {Ω : Type} [Finite Ω] [Nonempty Ω] (k : Probe Ω d) (D : ℝ) :
    ∃ (Y : Type) (_ : Finite Y) (f : q.U → Y),
      ∀ x y, f x = f y → k.Same D x.val y.val
  chips {p : ℕ} [Fact p.Prime] [Env] {T : Thermal (Cp p)}
    {g : Geo finiteKit} [Control g] [Split g] (X : Input T g) (r : T.Rated) :
    ∃ chips : ∀ s, WChip g p .base s,
      ∀ (d : Drift p) (q : d.Trial) j, X.Permute q.J q.R j →
        ∀ Ω [Finite Ω] [Nonempty Ω] (k : Probe Ω d) (t : ℝ), 0 ≤ t →
          j.good (fun i => k.ray (chips k.level) (q.pt i) (q.τ i * t))

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
