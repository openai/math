module

public import OAI.RepresentationTheory.Langlands.SCusp.SelfTwist
public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# Matrix frequency lemma (determinant probe), statement
-/

@[expose] public section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open BZ

/-- An additive lattice character seen on an open subgroup `1 + L` by a nonzero vector
has a dual realization at determinant valuation exactly the negative of the conductor.
This is a local replacement for the use of Godement–Jacquet. -/
class Frequency (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] : Prop where
  detect {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (σ : UPCusp K) (hr : 1 < σ.rank)
    (H : Subgroup (MGL σ.rank K)) (hc : IsCompact (H : Set (MGL σ.rank K)))
    (ho : IsOpen (H : Set (MGL σ.rank K)))
    {L : Type} [AddCommGroup L] [TopologicalSpace L] [CompactSpace L]
    (t : L →ₜ+ Matrix (Fin σ.rank) (Fin σ.rank) K)
    (hi : ∀ x, ∃ g ∈ H, g.val = 1 + t x)
    (he : ∀ g ∈ H, ∃ x, g.val = 1 + t x)
    (χ : AddChar L ℂ) (hlc : IsLocallyConstant χ)
    (v : σ.toIrr.rep) (hv : v ≠ 0)
    (eig : ∀ x (h : MGL σ.rank K), h.val = 1 + t x → σ.toIrr.rep.ρ h v = χ x • v) :
    ∃ Z : Matrix (Fin σ.rank) (Fin σ.rank) K, ord K (Matrix.det Z) = ↑(-conductor ψ σ) ∧
      ∀ x, χ x = ψ ((t x * Z).trace)

end OAI.RepresentationTheory.Langlands.SCusp
