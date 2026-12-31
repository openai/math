module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bill
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# From individual tests to weighted superpositions

On a normed parameter space feeding X charges. Ordinary deal X–Y at a
fixed mask, fixed Y charge. If a continuous linear reading agrees with
the paired value on test plaques whose span is dense, it agrees
everywhere provided their charges can be extended with controlled
quotes. The quote control can be just on the unit ball.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

universe u v

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall.{u} S} {y : Hall.{v} S} {M : Type} [GeneralizedBooleanAlgebra M]
  {d : Deal x y M} {bank : Bank S} {Ω : M}
  {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℂ W]
  {X : W →ₗ[ℂ] (x.cat → ℂ)} {ψ : y.cat → ℂ}

namespace Deal

/-- A linear family quoted on the unit ball. -/
def Quota (bank : Bank S) (X : W →ₗ[ℂ] (x.cat → ℂ)) : Prop :=
  ∃ (g : Booth x) (K : ℝ), g.Good ∧ ∀ w, ‖w‖ ≤ 1 → CQuotes bank g (X w) K

/-- Complex quoted at some booth. -/
def Tallied (bank : Bank S) (ψ : y.cat → ℂ) : Prop :=
  ∃ (h : Booth y) (L : ℝ), h.Good ∧ CQuotes bank h ψ L

private lemma continuous_of_unit_bound (f : W →ₗ[ℂ] ℂ) (C : ℝ)
    (h : ∀ w, ‖w‖ ≤ 1 → ‖f w‖ ≤ C) : Continuous f := by
  apply AddMonoidHomClass.continuous_of_bound f C
  intro w
  let D := Set.Ioi ‖w‖
  suffices hs : D ⊆ {r | ‖f w‖ ≤ C * r} by
    apply closure_minimal hs (isClosed_le continuous_const (continuous_const.mul continuous_id))
    rw [show D = Set.Ioi ‖w‖ from rfl, closure_Ioi]
    exact Set.mem_Ici.mpr le_rfl
  intro r (hr : ‖w‖ < r)
  have hp : 0 < r := (norm_nonneg _).trans_lt hr
  have hnorm : ‖(r : ℂ)⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,inv_mul_le_iff₀ hp]
    simpa using hr.le
  have b := h _ hnorm
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,inv_mul_le_iff₀ hp,mul_comm r] at b
  exact b

lemma Accounts.continuous_ink (a : d.Accounts bank) (hx : Quota bank X)
    (hy : Tallied bank ψ) : Continuous fun w => d.ink bank Ω (X w) ψ := by
  obtain ⟨g,K,hg,hx⟩ := hx
  obtain ⟨h,L,hh,hy⟩ := hy
  exact continuous_of_unit_bound (((d.ink bank Ω).flip ψ).comp X) _
    fun w hw => a.bound hg hh (hx w hw) hy Ω

lemma Accounts.from_plaque (a : d.Accounts bank) (hx : Quota bank X)
    (hy : Tallied bank ψ) (r : W →L[ℂ] ℂ) {P : Set W}
    (dense : Dense (Submodule.span ℂ P : Set W))
    (step : ∀ w ∈ P, d.ink bank Ω (X w) ψ = r w) (w) :
    d.ink bank Ω (X w) ψ = r w := by
  let q : W →L[ℂ] ℂ := ⟨((d.ink bank Ω).flip ψ).comp X, a.continuous_ink hx hy⟩
  have : q = r := ContinuousLinearMap.ext_on dense (fun {_} => step _)
  exact congrArg (fun g : W →L[ℂ] ℂ => g w) this

end Deal
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
