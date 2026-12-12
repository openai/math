module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Torsion.Realize

/-!
# Integral adèlic action

`adicHom Y` for a system with stable integral lattice. Use when
`IsAdic Y`; e.g. étale and `LatticeStable`.

Based on the earlier API `Torsion.Realize`, `One/J/Adelic/Package`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

open Groups Matrix Arith.Local

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable (Y : MumfordTate.Sys K n)

/-- Integral adèlic action exists on the standard lattice. -/
def IsAdic : Prop :=
  ∃ ρ : GK K →* GL n ZHat, Continuous ρ ∧ ∀ p σ, Y.rho p σ = realize ρ p σ

open Classical in
/-- Integral adèlic action, with trivial action fallback. -/
def adicHom : GK K →* GL n ZHat :=
  if h : IsAdic Y then h.choose else 1

namespace IsAdic

variable {Y}

lemma continuous (h : IsAdic Y) : Continuous (adicHom Y) := by
  rw [adicHom, dite_eq_left h]
  exact h.choose_spec.1

lemma realize_adicHom (h : IsAdic Y) (p : Nat.Primes) (σ : GK K) :
    realize (adicHom Y) p σ = Y.rho p σ := by
  rw [adicHom, dite_eq_left h]
  exact (h.choose_spec.2 p σ).symm

lemma adicHom_std (h : IsAdic Y) (p : Nat.Primes) (σ : GK K) :
    GeneralLinearGroup.map (ZHat.std p) (adicHom Y σ) = Y.rho p σ :=
  h.realize_adicHom ..

lemma adicHom_proj (h : IsAdic Y) (p : Nat.Primes) (σ : GK K) :
    GeneralLinearGroup.map ((algebraMap ℤ_[p] ℚ_[p]).comp (ZHat.proj p))
      (adicHom Y σ) = Y.rhoAdic p σ :=
  (Y.rhoAdic_eq_of_map (h.adicHom_std p σ)).symm

lemma eq_adicHom (h : IsAdic Y) (ρ : GK K →* GL n ZHat)
    (hρ : ∀ p σ, realize ρ p σ = Y.rho p σ) : ρ = adicHom Y :=
  realize_ext fun p σ => (hρ p σ).trans (h.realize_adicHom p σ).symm

lemma of_stable (het : Y.Etale) (h : ∀ (p : Nat.Primes) (σ : GK K),
    Y.rhoAdic p σ ∈ Set.range (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]))) :
    IsAdic Y := by
  refine exists_realize_of_local (fun z => Y.rho z.1 z.2) het.map_mul fun p => ?_
  choose y hy using h p
  refine ⟨fun σ => (y σ).val, continuous_matrix fun i j => ?_, fun σ => ?_⟩
  · refine continuous_induced_rng.mpr ?_
    change Continuous (fun σ =>
      (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (y σ)).val i j)
    simp_rw [hy]
    exact (Units.continuous_val.comp (het.continuous_rhoAdic p)).matrix_elem i j
  · change (GeneralLinearGroup.map (stdEmb p)
      (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (y σ))).val = _
    rw [hy, het.map_rhoAdic]

private lemma dual_realize (h : IsAdic Y) (p) (σ : GK K) :
    realize (glDual.comp (adicHom Y)) p σ = Y.dual.rho p σ := by
  rw [realize_apply, MonoidHom.comp_apply, map_glDual, h.adicHom_std]
  rfl

lemma dual (h : IsAdic Y) : IsAdic Y.dual := by
  refine ⟨_, ?_, fun p σ => (h.dual_realize p σ).symm⟩
  rw [ZHat.continuous_gl_iff']
  intro i j
  exact (Units.continuous_val.comp h.continuous.inv).matrix_elem j i

lemma adicHom_dual (h : IsAdic Y) : adicHom Y.dual = glDual.comp (adicHom Y) :=
  (h.dual.eq_adicHom _ h.dual_realize).symm

end IsAdic
end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
