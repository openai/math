module

public import OAI.NumberTheory.Langlands.BZ.Whittaker
public import OAI.NumberTheory.Langlands.BasicTop
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Gelfand-Kazhdan API

For irreducible admissible smooth representations of nonarchimedean GL:
inverse-transpose duality and uniqueness of Whittaker functionals.
-/

@[expose] public section
noncomputable section

namespace OAI.RepresentationTheory.Langlands.GK

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

def theta : MGL n K →ₜ* MGL n K :=
  ⟨MGL.contragredient.toMonoidHom, MGL.continuous_contragredient⟩

class Theory : Prop where
  dual_isIso {K : Type} [NontriviallyNormedField K] [LocallyCompactSpace K]
    [IsUltrametricDist K] {n : ℕ} {π : SmRep (MGL n K)} :
    π.Irred → π.Admissible → π.dual.IsIso (π.pull theta)
  wh_unique {K : Type} [NontriviallyNormedField K] [LocallyCompactSpace K]
    [IsUltrametricDist K] {n : ℕ} {π : SmRep (MGL n K)} :
    π.Irred → π.Admissible → ∀ {ψ : AddCharacter K}, ψ ≠ 1 →
      ∀ {L}, L ∈ BZ.wh ψ π → L ≠ 0 → ∀ {M}, M ∈ BZ.wh ψ π → ∃ c : ℂ, M = c • L

end OAI.RepresentationTheory.Langlands.GK
