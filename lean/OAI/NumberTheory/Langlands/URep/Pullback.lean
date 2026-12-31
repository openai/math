module

public import OAI.NumberTheory.Langlands.CompactUnitary
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Pullback of unitary matrix representations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.URep

variable {G H K : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] (X : URep G) (f : H →ₜ* G)

/-- Restriction/pullback. -/
@[instance_reducible]
def comp : URep H where
  dim := X.dim
  ρ := X.ρ.comp f
  continuous_ρ := X.continuous_ρ.comp f.continuous
  unitary a := X.unitary (f a)

@[simp] theorem dim_comp : (X.comp f).dim = X.dim := rfl

theorem ρ_comp (a : H) : (X.comp f).ρ a = X.ρ (f a) := rfl

@[simp] theorem char_comp (a : H) : (X.comp f).char a = X.char (f a) := rfl

theorem coeff_comp (i j : Fin X.dim) (a : H) :
    (X.comp f).coeff i j a = X.coeff i j (f a) := rfl

theorem act_comp (a : H) : (X.comp f).act a = X.act (f a) := rfl

@[simp] theorem comp_id : X.comp (.id G) = X := rfl

theorem comp_comp (e : K →ₜ* H) : (X.comp f).comp e = X.comp (f.comp e) := rfl

end OAI.NumberTheory.Langlands.URep
