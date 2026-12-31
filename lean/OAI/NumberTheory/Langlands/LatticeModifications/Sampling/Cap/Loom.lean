module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk.Petal
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Parameters
public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs
public import OAI.AlgebraicGeometry.Langlands.Berk.Inner
public import OAI.AlgebraicGeometry.Langlands.Berk.IsCurve.Curve

/-!
# Cap detection input and output
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Cap

open AlgebraicGeometry.Langlands
open Silk Berk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}

/-- The cap testing family, pulled to an enlarged torus. -/
structure Loom {I : Type} (f : I → Vec r (T K r)) (C : ℝ) (d : ℕ) : Prop where
  bound (i) (x : Leaf K r) : InDisk (x ∘ f i)
  degree : ∃ c : K, ‖c‖ = Real.exp (-C) ∧ ∀ i, Stroke K (c⁻¹ • f i) d
  residue : ∃ m : ℕ, 0 < m ∧ ∀ y : Leaf K r, ∃ i, ∀ x : Leaf K r,
    (∀ l, ‖x (f i l)‖ ≤ Real.exp (-C)) → Blur (coords x ^ m) (coords y ^ m)

/-- Torus cap potential of slope `s`, on a collar of width `ω`. -/
structure Warm (ω s : ℝ) (v : Vec r K → ℝ) : Prop where
  bound : ∃ B, ∀ x, Around ω x → |v x| ≤ B
  slope (x) : Around ω x → ∀ a : ℝ, a ≤ 0 → (∀ i, a ≤ heights x i) → s * a ≤ v x
  curve {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A] [Nontrivial A] (x : Vec r A)
    (h : ∀ z : A →ₐ[K] K, Around ω (z ∘ x)) (ha : IsCurve A) :
      WPSHOn (inner K A) (fun z => -v (z ∘ x))

variable (K)

/-- Interpolation/slope estimate promised by the analytical cap argument. -/
def Detection : Prop :=
  ∀ {r q p d : ℕ} {ω s C D j ε : ℝ}
    {I : Type} {f : I → Vec r (T K r)},
    0 < r → 0 < q → 0 < d → 0 < ω → 0 < s → 0 < j →
    0 < C → (q+1 : ℝ) * C < D → vg K D →
    Loom f C d → ∀ _b : Budget r q p d ε s j,
    ∃ ps : List I, j ^ r * ps.length * d ≤ (1+ε) * s ^ r ∧
    ∃ δ > 0, ∀ v, Warm ω s v → ∀ y, Spin y → v y < δ →
      ∃ i ∈ ps, ∃ x : Leaf K r, (∀ l, ‖x (f i l)‖ ≤ Real.exp (-D)) ∧
        v (coords x) < j * (D-C)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap
