module

public import OAI.NumberTheory.Langlands.GM.Torus

/-!
# Project out coefficients by the torus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


variable {G} {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma wt_coeff_zero_scalar (S : Finset (Weight G)) (f : Weight G → ℂ)
    (h : ∀ t : Tor G, ∑ w ∈ S, t w * f w = 0) : ∀ w ∈ S, f w = 0 := by
  apply linearIndependent_iff'.mp wt_indep S
  funext t
  simpa [Finset.sum_apply, mul_comm] using h t

lemma wt_coeff_zero (S : Finset (Weight G)) (f : Weight G → V)
    (h : ∀ t : Tor G, ∑ w ∈ S, t w • f w = 0) : ∀ w ∈ S, f w = 0 := by
  intro w hw
  let b := Module.Free.chooseBasis ℂ V
  refine b.ext_elem fun i => ?_
  change b.coord i (f w) = b.coord i 0
  rw [map_zero]
  refine wt_coeff_zero_scalar S (fun w => b.coord i (f w)) ?_ w hw
  intro t
  simpa using congrArg (b.coord i) (h t)

lemma wt_coeff_mem (S : Finset (Weight G)) (f : Weight G → V) (U : Submodule ℂ V)
    (h : ∀ t : Tor G, ∑ w ∈ S, t w • f w ∈ U) : ∀ w ∈ S, f w ∈ U := by
  intro w hw
  apply (Submodule.Quotient.mk_eq_zero U).mp
  refine wt_coeff_zero S (fun w => U.mkQ (f w)) ?_ w hw
  intro t
  simp only [← map_smul, ← map_sum]
  exact (Submodule.Quotient.mk_eq_zero U).mpr (h t)
