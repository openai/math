module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClassFormula
public import OAI.NumberTheory.Langlands.AG.GrassExpansion

/-!
# Coordinate sections at split depth

Decomposition data for `AG.Stripe` expansion, on `Fix.splitResidue`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Fix
open AG _root_.CategoryTheory

section Split

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (D : E → Fin n → ℤ) (e : E)

def splitSlices : Slices (splitResidue p k D e) (Fin n) where
  line := weightLine p k e
  rank := weightLine_rank p k e
  proj := weightProj p k D e
  bijective x := weightProj_bijective D e x

end Split

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChainOrientation p k n E] [CorrMatrix p k n E]
  {K : Type 1} [Field K] {φ : A (torus p k n E) →+* K}
  {ι : Frac n E ℚ →+* K}

lemma ClassFormula.weight (f : ClassFormula φ ι) (D : E → Fin n → ℤ) (e : E) :
    (splitSlices p k D e).Weight φ (fun i => ι (z ℚ e i)) :=
  ⟨f.chern e, ι.injective.comp (z_injective ℚ e)⟩

end Fix


end OAI.NumberTheory.Langlands.LatticeModifications
