module

public import OAI.NumberTheory.Langlands.LatticeModifications.Thermal
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WindCash

/-!
# Morning activation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission

open Supply PIT Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}

def Year.Open {S : Script} (x : Year K S) (m : S.Record) (p : x.Buttons) :=
  ∀ A ⊆ m.tray.kit.tokens, A.Steps → ∀ v, p m A v → Fire.Open x.bench.rank v

namespace Years

/-- Dimension is the constant slot dimension here (can relax using a variant
of Ashes). -/
def Cinders (x : Years K T) (U : UFrame I) (d : Deck U) (F : Face) (m : T.Records)
    (δ : ℕ) (w : (x.machine m).Back) (r : I → Vacuum.RateCard) :=
  ∀ᶠ i in U.f, Fire.Ashes (d.epoch.inn i) ((d.tray i).shelf F) δ r
    (fun j => (x.lamp m j).cost) (fun j => (w j).b)

/-- Ground ingredients. -/
structure Morning (x : Years K T) (U : UFrame I) (d : Deck U) (F : Face) (m : T.Records)
    (p : x.Buttons) (δ : ℕ) (w : (x.machine m).Back) (r : I → Vacuum.RateCard)
    (vol : (Col → ℝ) → ℝ) : Prop extends
    PIT.Thermal (m.station U F) (x.lamp m) d w r vol where
  cinders : x.Cinders U d F m δ w r
  yawning : ∀ᶠ i in U.f, (x i).Open (m i) (p i)

end Years
end Emission

open Filter

/-- Bare activation law. -/
class MorningLaw : Prop where
  age {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Emission.Years K T} {U d F m p δ w r vol} :
    x.Morning U d F m p δ w r vol →
    x.Equipped U p → F.Nonempty → m.decks d F →
    (∀ᶠ i in U.f, (m i).Sound) →
    x.Age U p (fun _ => δ) d F m

end OAI.NumberTheory.Langlands.LatticeModifications
