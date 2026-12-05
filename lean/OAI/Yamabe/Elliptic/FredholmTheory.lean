module

public import OAI.Analysis.Fredholm.Index
public import OAI.Yamabe.Elliptic.SmoothKernel
public import OAI.Yamabe.Elliptic.SobolevLaplacian
public import OAI.Yamabe.Elliptic.AdjointDef
public import OAI.Yamabe.Elliptic.L2Pairing
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Elliptic.InteriorRegularity

namespace OAI

/-!
Elliptic estimates, kernel and range descriptions, and index formulas for first-order
operators on closed manifolds.
-/

public section

namespace Yamabe.Elliptic

open Yamabe Yamabe.Manifolds Yamabe.Sobolev
open Function

sobModels X E

variable
  {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : VectorBundle X V} {Q : VectorBundle X W}
  {D : (X → V) → X → W} {D' : (X → W) → X → V}
  {σ : X → (E →L[ℝ] ℝ) → V → W} {σ' : X → (E →L[ℝ] ℝ) → W → V}
  {g : Riemannian X} {h : X → Gram V} {k : X → Gram W}
  (hD : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
  (hA : Adjoint g P Q h k D σ D' σ')
  (hinj : ∀ x ξ, ξ ≠ 0 → Injective (σ x ξ))
  (hbij : ∀ x ξ, ξ ≠ 0 → Bijective (σ x ξ))

open Module (finrank)

section

include hD hP hQ

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] hP
    hQ in
/-- Characterization of smooth kernel. -/
theorem FirstOrder.mem_smoothKernel {u : X → V} :
    u ∈ smoothKernel P D ↔ P.SmoothSection ⊤ u ∧ D u = 0 :=
  Fredholm.mem_smoothKernel hD

/-- Interior regularity. -/
theorem FirstOrder.regularity_local {x : X} (hx : Inside x)
    (hinj : ∀ ξ, ξ ≠ 0 → Injective (σ x ξ))
    {m : ℕ} [HighOrder m] {u : X → V} :
    P.MixedSection ⊤ (m+1) (fun (_ : ℝ) => u) 0 x →
    Q.MixedSection ⊤ (m+1) (fun (_ : ℝ) => D u) 0 x →
    P.MixedSection ⊤ (m+2) (fun (_ : ℝ) => u) 0 x :=
  by borelize X; exact Fredholm.regularity_local hD hP hQ hx hinj

end

variable [CompactSpace X] [Boundaryless X]

/-! ## Injective symbol -/

section

include hD hP hQ hinj

/-- Regularity for a first-order operator with injective symbol. -/
theorem FirstOrder.regularity {m : ℕ} [HighOrder m] {u : X → V} :
    P.SmoothSection 1 u → Q.SobolevSection (m+1) (D u) → P.SobolevSection (m+2) u :=
  by borelize X; exact Fredholm.regularity hD hP hQ hinj

/-- Smooth regularity. -/
theorem FirstOrder.smooth_of {u : X → V} :
    P.SmoothSection 1 u → Q.SmoothSection ⊤ (D u) → P.SmoothSection ⊤ u :=
  by borelize X; exact Fredholm.smooth_of hD hP hQ hinj

/-- Smooth kernel is finite-dimensional. -/
theorem FirstOrder.smoothKernel_finiteDimensional : FiniteDimensional ℝ (smoothKernel P D) :=
  by borelize X; exact Fredholm.smoothKernel_finiteDimensional hD hP hQ hinj

/-- Sobolev kernel is finite-dimensional. -/
theorem FirstOrder.ker_finiteDimensional (m : ℕ) [HighOrder m] :
    FiniteDimensional ℝ (sobolevOperator m P Q D).ker :=
  by borelize X; exact Fredholm.ker_finiteDimensional hD hP hQ hinj m

/-- Identify Sobolev kernel. -/
theorem FirstOrder.mem_ker {m : ℕ} [HighOrder m] {u : P.SobolevSections (m+1)} :
    u ∈ (sobolevOperator m P Q D).ker ↔ u.val ∈ smoothKernel P D :=
  by borelize X; exact Fredholm.mem_ker hD hP hQ hinj

theorem FirstOrder.finrank_ker (m : ℕ) [HighOrder m] :
    finrank ℝ (sobolevOperator m P Q D).ker = finrank ℝ (smoothKernel P D) :=
  by borelize X; exact Fredholm.finrank_ker hD hP hQ hinj m

end

/-! ## Bijective symbol -/

section

include hD hP hQ hbij

/-- Regularity in the square case also at the lowest Sobolev level we consider. -/
theorem FirstOrder.regularity_bijective {m : ℕ} [HighOrder m] {u : X → V} :
    P.SmoothSection 1 u → Q.SobolevSection m (D u) → P.SobolevSection (m+1) u :=
  by borelize X; exact Fredholm.regularity_bijective hD hP hQ hbij

theorem FirstOrder.isFredholm (m : ℕ) [HighOrder m] : (sobolevOperator m P Q D).IsFredholm :=
  by borelize X; exact Fredholm.isFredholm hD hP hQ hbij m

end

section

include hA hbij

/-- The image is the L² perpendicular of the smooth adjoint kernel. -/
theorem Adjoint.mem_range [MeasurableSpace X] [BorelSpace X]
    {m : ℕ} [HighOrder m] {f : Q.SobolevSections m} :
    f ∈ (sobolevOperator m P Q D).range ↔ ∀ v ∈ smoothKernel Q D', l2Pairing g k f v = 0 :=
  Fredholm.mem_range hA hbij

/-- Smooth solvability criterion. -/
theorem Adjoint.solvable_iff [MeasurableSpace X] [BorelSpace X]
    {f : X → W} (hf : Q.SmoothSection ⊤ f) :
    (∃ u, P.SmoothSection ⊤ u ∧ D u = f) ↔ ∀ v ∈ smoothKernel Q D', l2Pairing g k f v = 0 :=
  Fredholm.solvable_iff hA hbij hf

theorem Adjoint.finrank_coker (m : ℕ) [HighOrder m] :
    finrank ℝ (Q.SobolevSections m ⧸ (sobolevOperator m P Q D).range) = finrank ℝ (smoothKernel Q D') :=
  by borelize X; exact Fredholm.finrank_coker hA hbij m

theorem Adjoint.index (m : ℕ) [HighOrder m] :
    (sobolevOperator m P Q D).index =
      (finrank ℝ (smoothKernel P D) : ℤ) - finrank ℝ (smoothKernel Q D') :=
  by borelize X; exact Fredholm.index hA hbij m

end

/-! ## Laplacian -/

/-- A product of two first-order operators is Fredholm of index zero,
assuming a symbol condition: the composite symbol on nonzero covectors
has no nonnegative real eigenvalue. No adjoint hypothesis needed. -/
theorem FirstOrder.lap_fredholm (hD : FirstOrder P Q D σ) (hD' : FirstOrder Q P D' σ')
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hs : ∀ x ξ v (t : ℝ), 0 ≤ t → (0 < t ∨ ξ ≠ 0) →
      t • v = σ' x ξ (σ x ξ v) → v = 0)
    (m : ℕ) [HighOrder m] (t : ℝ) :
    (sobolevLaplacian m P Q D D' t).IsFredholm ∧ (sobolevLaplacian m P Q D D' t).index = 0 :=
  by borelize X; exact Fredholm.lap_fredholm hD hD' hP hQ hs m t

omit [Boundaryless X] in
theorem FirstOrder.sobolevLaplacian_val (hD : FirstOrder P Q D σ) (hD' : FirstOrder Q P D' σ')
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    {m : ℕ} [HighOrder m] (t : ℝ) (u : P.SobolevSections (m+2)) :
    (sobolevLaplacian m P Q D D' t u).val = D' (D u) + t • u.val :=
  by borelize X; exact Fredholm.sobolevLaplacian_val_gen hD hD' hP hQ t u

section

include hA

omit [Boundaryless X] in
theorem Adjoint.sobolevLaplacian_val {m : ℕ} [HighOrder m] (t : ℝ) (u : P.SobolevSections (m+2)) :
    (sobolevLaplacian m P Q D D' t u).val = D' (D u) + t • u.val :=
  by borelize X; exact Fredholm.sobolevLaplacian_val hA t u

include hinj

theorem Adjoint.lap_regularity {m : ℕ} [HighOrder m] {t : ℝ} {u : X → V} :
    P.SmoothSection 2 u → P.SobolevSection m (D' (D u) + t • u) → P.SobolevSection (m+2) u :=
  by borelize X; exact Fredholm.lap_regularity hA hinj

theorem Adjoint.lap_smooth {t : ℝ} {u : X → V} :
    P.SmoothSection 2 u → P.SmoothSection ⊤ (D' (D u) + t • u) → P.SmoothSection ⊤ u :=
  by borelize X; exact Fredholm.lap_smooth hA hinj

theorem Adjoint.lap_isFredholm (m : ℕ) [HighOrder m] (t : ℝ) :
    (sobolevLaplacian m P Q D D' t).IsFredholm :=
  by borelize X; exact Fredholm.lap_isFredholm hA hinj m t

theorem Adjoint.lap_index (m : ℕ) [HighOrder m] (t : ℝ) :
    (sobolevLaplacian m P Q D D' t).index = 0 :=
  by borelize X; exact Fredholm.lap_index hA hinj m t

theorem Adjoint.lap_bijective (m : ℕ) [HighOrder m] {t : ℝ} :
    0 < t → Bijective (sobolevLaplacian m P Q D D' t) :=
  by borelize X; exact Fredholm.lap_bijective hA hinj m

theorem Adjoint.lap_mem_range [MeasurableSpace X] [BorelSpace X]
    {m : ℕ} [HighOrder m] {t : ℝ} {f : P.SobolevSections m} :
    f ∈ (sobolevLaplacian m P Q D D' t).range ↔
      ∀ v, P.SmoothSection ⊤ v → D' (D v) + t • v = 0 → l2Pairing g h f v = 0 :=
  Fredholm.lap_mem_range hA hinj

theorem Adjoint.lap_mem_ker_zero
    {m : ℕ} [HighOrder m] {u : P.SobolevSections (m+2)} :
    u ∈ (sobolevLaplacian m P Q D D' 0).ker ↔ u.val ∈ smoothKernel P D :=
  by borelize X; exact Fredholm.lap_mem_ker_zero hA hinj

end

end Yamabe.Elliptic

end

end OAI
