module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Travel
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Entry
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Permute
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct

/-!
# Active motion theorem

Statement of the travel theorem for any projection tested by finite
jets from suitable optics. The criterion only mentions tests on candidate
pressure ramps; in particular a canvas is not needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open EN MT Thick Filter Thread

variable {p : ℕ} [Fact p.Prime]

/-- Hypotheses for movement on finite sensors:
the optic arises from calibrated thermal input, and admissible actions
support analytic permutations. -/
def Engine {g : Geo finiteKit} (D : Jets g p) (adm : Admissibility p g) : Prop :=
  ∃ (T : Thermal (Cp p)) (X : Input T g), T.Rated ∧
    D = makeJets (makeOptic X) ∧
    ∀ d q j, adm d q j → X.Permute q.J q.R j

/-- Travelers. -/
class MotionAPI : Prop where
  travels [EmCoreTheorem] {gs : ℕ → Geo finiteKit}
    [∀ j, Control (gs j)] [∀ j, Split (gs j)]
    {G : Geo Thick.kit} [Control G] [Split G] (L : GeoLimit gs G)
    {p : ℕ} [Fact p.Prime] (ds : ∀ i, Jets (gs i) p)
    (adm : ∀ i, Admissibility p (gs i))
    (eng : ∀ᶠ i in Thick.U.f, Engine (ds i) (adm i))
    {K : GField} {a : Nat.Primes} {C : Projection G K a}
    {σ : K →+* Cp p} {phase : PhaseData K.G}
    (h : C.Testing L (series ds K σ) phase)
    (ρ : Gp p → K.G) (hr : ∀ g x, σ (ρ g x) = g • σ x) :
    C.Travels L adm ρ

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
