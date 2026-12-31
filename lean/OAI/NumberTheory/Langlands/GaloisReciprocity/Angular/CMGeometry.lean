module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMNegative
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos.CMPositive

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

/-- Supplies the finite geometry required for CM synthesis,
for fixed dimension parameters and sufficiently large `L`. -/
structure MeshOK {r : ℕ} (K : YKit r) (d : ℕ) (L : ℝ) : Prop where
  good : K.Good L
  neg {N n J : ℕ} (s : Scale L N n J) (pow : ∃ k : ℕ, N = 5 ^ k) :
    ∃ B : BinKit N, (Nat.card B.Bin : ℝ) ≤ Real.exp L ^ 201 ∧
      ∀ {ω : Tone d r}, ω.Bounded L → ∀ {γ : Fin J → ℝ},
      (∀ j, N * |γ j| ≤ (Real.exp L ^ 100)⁻¹) →
      Neg.Estimates K n B L ω γ
  pos {N n J : ℕ} (s : Scale L N n J) {ω : Tone d r} (hω : ω.Bounded L)
      {θ : Fin J → ℝ} (hθ : ∀ j, N * |θ j| ≤ n / Real.exp L ^ 100) :
    Pos.Estimates N n K L ω θ
  noise {N J : ℕ} (hN : Real.exp L ^ 2000 ≤ (N : ℝ)) (hJ : (J : ℝ) ≤ Real.exp L) :
    ∃ P : Pos.Kit N d J, P.Good L

class CMGeometry : Prop where
  mesh (r d : ℕ) : ∀ᶠ L in Filter.atTop, ∃ K : YKit r, MeshOK K d L

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
