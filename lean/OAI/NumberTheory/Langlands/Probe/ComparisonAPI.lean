module

public import OAI.NumberTheory.Langlands.Probe.Relay
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.Underlying

/-!
# Comparison principle for pricing models (P4)
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open DG CategoryTheory

/-- Model comparison: estimates relayed between the evaluation prices
lift to sharp phase bounds between probe prices.
Requires enhancement on the probe side, not on the coefficient side.
See `Comparison` for the proof via the phase relation principle.
-/
class ComparisonAPI : Prop where
  reach {ι : Type} [Fintype ι] {d : ι → ℕ}
    {C D : DGCat.{0}} [Stable C] [Stable D] {A B : TriCat.{0}}
    {Γ : (ι → ℚ) → C.triCat ⥤ A} {Δ : (ι → ℚ) → D.triCat ⥤ B}
    {P Q V W} (F : Enh C D) {a b : ℝ}
    (v : View d Γ P V) (m : Model d Δ Q W)
    (r : Relay Γ Δ P Q F.h a b) {z} (hz : z ∈ upper) :
    Reached (V z) (W z) F.h a b

end OAI.NumberTheory.Langlands.Probe
