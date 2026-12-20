module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Advance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

namespace Plan

/-- LP precision u and constant A in the tuning range for p. -/
structure Tune (p : Plan K) (u A : ℝ) : Prop where
  constant : 10000*p.C ≤ A
  large : A ≤ u
  double : p.g = 2*u

namespace Tune
variable {p : Plan K} {u A : ℝ} (t : p.Tune u A)
include t

theorem bounds : 1 ≤ u ∧ 10000*p.C ≤ A ∧ A ≤ u ∧ p.g = 2*u :=
  ⟨by cash only [t.constant,t.large],t.constant,t.large,t.double⟩

theorem tiny : 20*p.eps ≤ exp (-u) := by
  unfold eps
  lcash only [t.bounds]

theorem soft_fee (soft : p.soft = true) {Δ} (nn : 0 ≤ Δ) :
    p.feeFor Δ ≤ exp (-u) * (1+Δ) := by
  have s : p.spread ≤ 3*p.eps := by
    have f : p.fee ≤ p.eps := by simpa only [ite_eq_left soft,eps] using p.good.fee_le
    unfold spread θ; cash only [f]
  have m : 1000*p.C*p.eps ≤ exp (-u) := by
    unfold eps
    lcash only [t.bounds,1000*p.C]
  have n : p.spread * (10*p.eps) ≤ 30*p.eps := by lcash only [s]
  rw [feeFor,quote,ite_eq_left soft,add_sub_cancel_left,toll]
  cash only [m,n,s,t.tiny,nn]

theorem crude_fee (hard : p.soft = false) {Δ} (nn : 0 ≤ Δ) :
    p.feeFor Δ ≤ 500*(p.C*u^2) * (Δ + p.eps) := by
  have c : p.C ≤ p.C*u^2 := by lcash only [t.bounds]
  have f : p.fee ≤ 4*(p.C*u^2) := by
    apply p.good.fee_le.trans
    rw [ite_eq_right (by simp [hard]),t.double]
    exact le_of_eq (by ring)
  generalize p.C*u^2 = v at c f ⊢
  have s : p.spread ≤ 10*v := by unfold spread θ; cash only [c,f]
  rw [feeFor,quote,ite_eq_right (by simp [hard]),toll]
  cash only [c,s,nn]

theorem hard_fee (hard : p.soft = false) {Δ d} (nn : 0 ≤ Δ)
    (b : Δ ≤ d + 3*p.eps + 3*u/p.t.L) :
    p.feeFor Δ ≤ (A * u^4) * (max 0 d + exp (-u) + (p.t.L:ℝ)⁻¹) := by
  apply (t.crude_fee hard nn).trans
  have i : d ≤ 3*u * max 0 d := by cash only [t.bounds]
  have j : 4*p.eps ≤ 3*u * exp (-u) := by lcash only [t.bounds,t.tiny]
  have x : Δ + p.eps ≤ 3*u * (max 0 d + exp (-u) + (p.t.L:ℝ)⁻¹) := by cash only [i,j,b]
  apply (mul_le_mul_of_nonneg_left x (by lcash only)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by lcash only [t.bounds]) (by positivity)

end Tune
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
