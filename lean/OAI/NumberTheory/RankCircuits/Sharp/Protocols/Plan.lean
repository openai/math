module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Floor
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Flight
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.BandCost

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

open Encoder

/-- Geometry for perturbation design. -/
structure Plan (K : Type) [Field K] [NumberField K] extends Design K where
  t : Wing
  C : ℝ
  D : ℝ
  B : ℝ
  g : ℝ
  soft : Bool
  abs : 1 ≤ C
  field : 1 ≤ D
  bound : 1 ≤ B
  large : C ≤ g
  good : toDesign.Good soft t.m t.L t.a t.b g C D B
  roomy : ∀ i, B ≤ toDesign.w i

attribute [scoped cash_rule rhs] Plan.abs Plan.field Plan.bound Plan.large

namespace Plan

variable (p : Plan K)

abbrev d := p.toDesign

/-- Energy multiplier per lane. -/
def u := 1 / (dimℚ K * p.t.L)

/-- Height multiplier per lane. -/
def h := p.t.a / p.t.L

def θ := 2 * p.fee
def price (i) := p.t.a * (p.band i).mu

def eps := exp (-p.g)

def size := log (Nat.card p.M)
def error (i) := ∑ σ, exp (-p.prec i σ)
def ideal (i) := HR.vol K (p.w i) - (p.band i).ell

/-- Designed noise entropy cap, per lane. -/
def shelf (i) := p.ideal i + 4 * p.error i

/-- Designed noise entropy cap in working units. -/
def limit (i) := p.u * p.shelf i

/-- Reference cost, one sensor, in working units. -/
def refCost (i) := p.h * (p.band i).target K


theorem eps_pos : 0 < p.eps ∧ p.eps ≤ 1 := by unfold eps; constructor <;> lcash only
theorem θ_pos : 0 < p.θ := by unfold θ; lcash only [p.good.fee_pos]
theorem u_pos : 0 < p.u := by unfold u; lcash only
theorem h_pos : 0 < p.h := by unfold h; lcash only

theorem price_bound (i) : 0 < p.price i ∧ p.price i ≤ p.C := by
  unfold price
  let b := p.band i
  exact ⟨by lcash only, by lcash only [p.good.lower i,band_ell b,ell_one b (p.good.ratio i)]⟩

theorem error_bound (i) : 0 ≤ p.error i ∧ p.error i ≤ dimℚ K := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => (exp_pos _).le
  · have m : p.error i ≤ ∑ _σ : Arch K, (1 : ℝ) :=
      Finset.sum_le_sum fun σ _ => by lcash only [p.good.lo i σ]
    simpa [NumberField.Embeddings.card] using m

end Plan

attribute [scoped cash_rule rhs] Plan.eps_pos Plan.θ_pos Plan.u_pos Plan.h_pos Plan.price_bound
  Plan.error_bound

namespace Plan
variable (p : Plan K)

theorem errors : ∑ i, p.u * p.error i ≤ p.eps := by
  rw [←Finset.mul_sum,u]
  have b : ∑ i, p.error i ≤ dimℚ K * p.t.L * p.eps := p.good.errors
  lcash only [b]


theorem mass (c : ℝ) :
    p.u * (dimℚ K * p.t.L * c) = c := by
  have d : 0 < dimℚ K := by lcash only
  have l : 0 < (p.t.L:ℝ) := by lcash only
  unfold u; field_simp

theorem price_eq (i) :
    p.h * ((p.band i).mu / dimℚ K) = p.price i * p.u := by unfold h price u; ring

theorem price_batch (i) (x : Batch P K) :
    p.h * x.excess (p.band i) 1 =
    p.h * x.h - p.price i * (p.u * x.e) := by
  rw [Batch.excess,Nat.cast_one,one_mul,mul_sub,←mul_assoc,p.price_eq,mul_assoc]

variable [Fintype N] [Nonempty N]

theorem emul (c : ℝ) : p.t.eu K N * (lanes N * c) = p.u * c := by
  rw [←mul_assoc, (p.t.per_lane N).1]; rfl

theorem hmul (c : ℝ) : p.t.hu N * (lanes N * c) = p.h * c := by
  rw [←mul_assoc, (p.t.per_lane (K := K) N).2]; rfl

end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
