module

public import OAI.NumberTheory.Langlands.FRep.LocalHT
public import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
public import OAI.NumberTheory.Langlands.FRepMatrix
public import OAI.NumberTheory.Langlands.Cp.SenBasic

/-!
# Cp frames computing local labels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands


open Filter Topology Module

namespace HTFrame

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Apply a coefficient embedding. -/
def coeff (σ : Gp p) : QpBar p →+* Cp p :=
  (algebraMap _ _).comp σ.toRingHom

/-- Diagonal indexed by candidate labels. -/
def diagonal (w : ι → ℤ) (t : Cp p) : Matrix ι ι (Cp p) :=
  Matrix.diagonal (fun j => t ^ w j)

/-- A `Cp` frame of Hodge–Tate periods (for sufficiently small Galois elements). -/
def IsFrame (c : ClosureHom ℚ_[p] K) (σ : Gp p) (A : AbsGal K → Matrix ι ι (QpBar p))
    (w : ι → ℤ) (M : Matrix ι ι (Cp p)) : Prop :=
  IsUnit M ∧ ∀ᶠ g in 𝓝 1,
    (A g).map (coeff σ) * (c.galMap g • M) =
      M * diagonal w (algebraMap ℚ_[p] (Cp p) (cycloQ K p g))

end HTFrame

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

lemma ClosureHom.exists_map_label (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base)
    (τ : PEmbedding p K) :
    ∃ σ : Gp p, ∀ x, c.bar (σ (τ.1 x)) = algebraMap K _ x := by
  let υ : PEmbedding p K :=
    ⟨c.emb (c.finite_of_padic hc), c.isometry_fixedBaseEquiv hc⟩
  obtain ⟨σ, hσ⟩ := τ.exists_map_eq υ
  refine ⟨σ, fun x => ?_⟩
  change c.bar ((τ.map σ).1 x) = _
  rw [hσ]
  exact c.bar_emb _ _

open HTFrame

/-- Consequence of the graded comparison, with uniqueness by Tate's theorem. -/
class GeoFrameAPI [PeriodRings] : Prop where
  htFrame {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal K)} (h : X.LocalGeometric)
      (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base)
      (τ : PEmbedding p K) (σ : Gp p)
      (hσ : ∀ x, c.bar (σ (τ.1 x)) = algebraMap K _ x)
      {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι (QpBar p) X) :
    (∃ w M, IsFrame c σ (X.toMatrix b) w M) ∧
      ∀ w M, IsFrame c σ (X.toMatrix b) w M → X.localHT τ = Finset.univ.val.map w

namespace FRep.LocalGeometric
export GeoFrameAPI (htFrame)
end FRep.LocalGeometric

end OAI.NumberTheory.Langlands
