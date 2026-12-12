module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Thin

/-!
# Common bank for positive Taylor orders

*Arithmetic estimates* K.3.3.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems Matrix PowerSeries
open scoped _root_.Topology Matrix.Norms.L2Operator Kronecker Polynomial

variable {A G : Type} [CommRing A] [Group G] [Fintype G]
  (B : PuncturedLineData A) (F : Torsor B.B G)
  (fr : Kit B F)

section
variable
  {R : Type} [CommRing R] (σ : qbar →+* R)
  {U : Type} [Fintype U] [DecidableEq U] (ρ : G →* Equiv.Perm U)

/-- Packet readout at normalized coordinate z, as a length m jet (in
offset from z). Input at x, normalization scale s, reading at y. -/
def sweep (x : F →+* R) (s : R) (d : ℕ)
    (z : R) (y : F →+* R) (m : ℕ) :
    Matrix (U × Fin m) (U × Fin d) R :=
  jetMat m (fr.row ρ (cut B F σ y s)) *
    ((1 ⊗ₖ translateMat m d z) * jetMat d (fr.col ρ (cut B F σ x s)))

end

variable (σ : qbar →+* ℂ)
  {U : Type} [Fintype U] [DecidableEq U] (ρ : G →* Equiv.Perm U)

/-- Decoder: low-degree polynomials give both a section and jet readouts. -/
structure Comb (e : F) (d t w : ℕ) where
  jet (s z : ℂ) (y : F →+* ℂ) (m : ℕ) :
    (fr.I × U → Polynomial.degreeLT ℂ w) →ₗ[ℂ] (U × Fin m → ℂ)
  /-- The decoder's linear jet reading *is* taking Taylor coefficients
  of the section formula, in any window. -/
  sounds (s z : ℂ) (y : ℂ → F →+* ℂ) {m} (q) (i : U × Fin m)
      (_sit : ∀ u, ContinuousAt (fun x => y x u) 0)
      (_base : ∀ᶠ x in 𝓝 0, (y x).comp (origin B F) = (y 0).comp (origin B F))
      (_move : ∀ᶠ x in 𝓝 0, y x (coord B F) = y 0 (coord B F) + s * x) :
    jet s z (y 0) m q i =
      tcoeff (fun x => (z + x) ^ d * (y x e ^ (t+1) *
        (fr.row ρ (price σ (y x)) *ᵥ (fun j => (q j).val.eval (z+x))) i.1)) 0 i.2.val

/-- Reading along a parameter arc, at fixed normalized coordinate z.
Allow arbitrary constant matrix on the output side (P at left),
in particular translation-and-truncation. -/
def InBank [Algebra ℚ A] (b : A →+* qbar) {e : F} {d t w : ℕ}
    (c : Comb B F fr σ ρ e d t w) : Prop :=
  ∀ (x : ℂ → F →+* ℂ) (s : ℂ → ℂ),
    (∀ u, AnalyticAt ℂ (fun τ => x τ u) 0) → AnalyticAt ℂ s 0 →
    (∀ᶠ τ in 𝓝 0, LinesUp B F b true σ (x τ)) →
    ∀ (i : ℕ) (v : U × Fin d → ℂ),
    ∃ q, ∀ (z : ℂ) (y : ℂ → F →+* ℂ),
      (∀ u, AnalyticAt ℂ (fun τ => y τ u) 0) →
      (∀ᶠ τ in 𝓝 0,
        (y τ).comp (origin B F) = (x τ).comp (origin B F) ∧
          y τ (coord B F) = x τ (coord B F) + s τ * z) →
      ∀ (m : ℕ) {W : Type} [Fintype W] [DecidableEq W]
        (P : Matrix W (U × Fin m) ℂ),
        let T := fun τ => P * sweep B F fr σ ρ (x τ) (s τ) d z (y τ) m
        AnalyticAt ℂ T 0 ∧ (i ∈ Set.Icc 1 t →
          tcoeff T 0 i *ᵥ v = P *ᵥ c.jet (s 0) z (y 0) m q)

/-- One space suffices for sections, positive jets and final steps. -/
def Bank : Prop :=
  ∀ {A G : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    [Group G] [Fintype G]
    (B : PuncturedLineData A) (F : Torsor B.B G) (fr : Kit B F),
  ∃ (L : ℕ) (e : F), ∀ (b : A →+* qbar), Ready B F fr b true →
  ∀ (σ : qbar →+* ℂ) {U : Type} [Fintype U] [DecidableEq U]
    (ρ : G →* Equiv.Perm U) (d t : ℕ),
  ∃ (w : ℕ) (c : Comb B F fr σ ρ e d t w),
    Module.Finite ℂ (fr.I × U → Polynomial.degreeLT ℂ w) ∧
    Module.finrank ℂ (fr.I × U → Polynomial.degreeLT ℂ w) ≤
      L * (1 + t) * Fintype.card U ∧
    InBank B F fr σ ρ b c

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
