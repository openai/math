module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Interval

/-!
# Comparing weights through a price terrain change

A recut moves a marked class from B to A via L.
The price comparison uses a joint book on A. At a wall the joint stamp must
annihilate the congruence ideal.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WTProgram

open AG Ordnance Lab
variable {R : Roster} {S T : Shape R} [BM (Space R.k)] [WTProgram R]

def Tilt (A : Ordnance S) (B : Ordnance T)
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    (dA : Dial S σ) (dB : Dial T τ)
    (i : R.I) (j : ℕ) (eA : (S.profile i).Aux → ℕ) (eB : (T.profile i).Aux → ℕ)
    (c : A.ChartBook ρ)
    (f : Chord (B.usingLabels A.D) τ A ρ)
    (g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (s : Interval)
    (L : MarkCH A.D.wtRep (T.profile i).word →ₗ[ℂ]
      MarkCH A.D.wtRep (S.profile i).word) : Prop :=
  ∀ ⦃μ ν ω a k⦄,
    ((B.usingLabels A.D).alcove dB).Trusted μ →
    (A.alcove dA).Trusted ν →
    s.Listener ω →
    ((B.usingLabels A.D).alcove dB).FromBelow c f.call f.width a μ ω →
    (A.alcove dA).FromBelow c Eq g k ν ω →
    ∀ z, a * run (B.usingLabels A.D) dB i j eB μ z =
      s.ratio * k * run A dA i j eA ν (L z)

end WTProgram
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
