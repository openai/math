module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GeometricDefs

/-!
# Degree: range of conventions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open Set Filter Topology Matrix


open MumfordTate Groups Degree

structure DegreeCoverage : Prop where
  /-- Even a presentation of such a period by a *rational* function
  is covered: in fact the rational function is regular. -/
  regularity (pp : Deep.PP) (K : IntermediateField ℚ ℂ) [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n) (hX : Geometric pp K X)
    (P : GL n ℂ)
    (hP : P = X.P ∨ ∃ A, P = A * X.P ∧ ∀ i j, A i j ∈ qbar)
    (p q : Poly n) (hq : ev q P⁻¹ ≠ 0)
    (hpq : ev p P⁻¹ / ev q P⁻¹ ∈ localized) :
    ∃ r : Poly n, ev r P⁻¹ = ev p P⁻¹ / ev q P⁻¹ ∧
      ∀ h ∈ T P, ev p h = ev q h * ev r h
  /-- Can use any representative (element of conjugacy class) instead of μ. -/
  representative (K : IntermediateField ℚ ℂ)
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n) (P : GL n ℂ)
    (ht : OnT X P) (p : Poly n) (d : ℕ) (hp : ev p P⁻¹ ∈ integralSpan d)
    (μ : ℂˣ →* GL n ℂ) (hμ : ∀ t, μ t ∈ X.mt RI.hod) (hs : GrSplitting (X.F RI.hod) μ)
    (ν : ℂˣ → GL n ℂ) (hν : ∃ a ∈ X.mt RI.hod, ∀ t, ν t = a * μ t * a⁻¹)
    (σ : GalC) (g h : GL n ℂ) (hg : g ∈ X.mt RI.hod) (hh : h ∈ T P) :
    (∀ t : ℂˣ, g * twist σ (ν (twist σ.symm t)) * h ∈ T P) ∧
      HasDegree (fun t => ev p (g * twist σ (ν (twist σ.symm t)) * h)) d
  /-- Also covers inverse torsors for all archimedean geometric systems over qbar,
  since all the data for the statement can be found in a system of the above form.
  (Here pp itself is existential; only using this to apply the statements above.) -/
  arch {n : Type} [DecidableEq n] [Fintype n] (Z : HSys n) (hZ : HGeometric Z) :
    ∃ (pp : Deep.PP) (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Sys K n),
      Geometric pp K X ∧ X.P = Z.P ∧ X.mt RI.hod = Z.mt id ∧ X.F RI.hod = Z.F id

/-- Weight-space characterization. -/
def SplittingCheck : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {K : IntermediateField ℚ ℂ}
    {I : Type} (X : RSys K I n) (h : HT → I), X.IsMHS h →
    ∀ μ : ℂˣ →* GL n ℂ, Regular μ →
      (GrSplitting (X.F h) μ ↔
        ∀ i : ℤ, X.F h i =
          Submodule.span ℂ {v | ∃ j ≥ i, ∀ t, (μ t).val *ᵥ v = (t : ℂ)^j • v})

end OAI.NumberTheory.Transcendence.KZ
