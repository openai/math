module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac

/-!
# Finite comparison across recuts
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Almanac

open AG Ordnance

variable {R : Roster} {S T : Shape R} [BM (Space R.k)] [Biv (Space R.k)]

/--
After applying `L` on bounded inputs, the measurements of B compare to
the measurements of A by duets at interval `s` in the joint book `c`.
In particular this compares finite witnesses supplied in either
chamber by the almanac.

The radius change is `r`.
-/
def Recut (p : Almanac R) (A : Ordnance S) (B : Ordnance T)
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    (dA : Dial S σ) (dB : Dial T τ)
    (i : R.I) (j : ℕ) (eA : (S.profile i).Aux → ℕ) (eB : (T.profile i).Aux → ℕ)
    (c : A.ChartBook ρ)
    (f : Chord (B.usingLabels A.D) τ A ρ)
    (g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (s : Interval)
    (r : ℕ → ℕ)
    (L : ∀ a, Input T i a → Input S i (r a)) :=
  ∀ a (x : Input T i a) u v,
    p.sign (B.usingLabels A.D) dB i j eB x u →
    p.sign A dA i j eA (L a x) v →
    Duets B c f (.plain _ g) s u v

end WT.Almanac
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
