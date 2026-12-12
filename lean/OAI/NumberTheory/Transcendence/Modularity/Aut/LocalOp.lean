module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GLocal
public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Local Hecke operators

Left representations. Definitions on whole representation (not just
level-fixed spaces).
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

variable {q : Primes} {R : Type*} [Semiring R] (π : Rep R (GLq q))

/-- Operator at level Γ₁. -/
def U : Module.End R π :=
  ∑ j : Fin q, π.ρ (n q j.val * a q (πq q))

/-- Spherical Hecke. -/
def T : Module.End R π :=
  U π + π.ρ (d q (πq q))

/-- Central. -/
def S : Module.End R π :=
  π.ρ (z q (πq q))

/-- Iwahori trace. -/
def trI : Module.End R π :=
  1 + ∑ j : Fin q, π.ρ (n q j.val * w q)

theorem U_apply (v : π) :
    U π v = ∑ j : Fin q, π.ρ (n q j.val * a q (πq q)) v := by
  simp [U, LinearMap.sum_apply]

theorem T_apply (v : π) :
    T π v = U π v + π.ρ (d q (πq q)) v := rfl

theorem S_apply (v : π) : S π v = π.ρ (z q (πq q)) v := rfl

theorem trI_apply (v : π) :
    trI π v = v + ∑ j : Fin q, π.ρ (n q j.val * w q) v := by
  simp [trI, LinearMap.sum_apply]

variable {π} {σ : Rep R (GLq q)} (f : π.ρ.IntertwiningMap σ.ρ) (v : π)

theorem map_U : f (U π v) = U σ (f v) := by
  simp only [U_apply, map_sum, f.isIntertwining]

theorem map_T : f (T π v) = T σ (f v) := by
  simp only [T_apply, map_add, map_U, f.isIntertwining]

theorem map_S : f (S π v) = S σ (f v) :=
  f.isIntertwining _ _ _ _

theorem map_trI : f (trI π v) = trI σ (f v) := by
  simp only [trI_apply, map_add, map_sum, f.isIntertwining]

end OAI.NumberTheory.Transcendence.Modularity.GLq
