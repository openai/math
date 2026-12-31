module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Budget

/-!
# Marked toll contact bridge (cut)
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Set Classical

/-- Rent formulas at a sufficiently large finite local Galois quotient. -/
class RentAPI : Prop where
  formulas {S : OpenSubgroup (AbsGal ℚ)} (M : Mark S) (q : Nat.Primes)
    (L : FiniteGaloisIntermediateField ℚ_[q.val] (QpBar q.val)) [Fintype Gal(L/ℚ_[q.val])] :
    let f : Gp q.val →* Gal(L/ℚ_[q.val]) := AlgEquiv.restrictNormalHom L
    let J := (M.J q).map f
    AbsGal.inertia ℚ_[q.val] ⊓ f.ker ≤ M.J q →
    M.exterior q = ∑ g ∈ {g | g ∉ J}.toFinset, Ram.contactR (K := ℚ_[q.val]) (L := L) g ∧
    M.fraction q = Nat.card J / (ramIndex ℚ_[q.val] L : ℝ)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
