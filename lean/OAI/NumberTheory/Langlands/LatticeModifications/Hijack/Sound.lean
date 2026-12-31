module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cash
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.BankTest
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big

/-!
# Sounding a single bank

Combinable row reports in energy units. Paper 4 "The price of one
coordinate".
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Rates EN Real
set_option autoImplicit false

universe u
variable {K : LabelKit} {G : Geo K} {A : Lab K} {m : Micro}

/-- Raw quote outputs at one row or a whole bank. -/
structure Sound (G : Geo K) (A : Lab K) where
  /-- Rate difference. -/
  diff : ℝ
  /-- Band length credit (scaled by mass). -/
  gain : ℝ
  /-- Quoted proxies for the various points on the radial chord. -/
  trip : ℝ → State G A

def Sound.rebate (L : Sound G A) (E h ρ : ℝ) :=
  (E - (1-ρ)*L.diff - L.gain)*h

def Sound.probe (L : Sound G A) (E h ρ : ℝ) : Radial G A where
  tip := L.trip 2
  rebate := L.rebate E h ρ

/-- Metric and clearance properties, additive. `h` base duration,
`ρ` ratio of cooled to full temperature (close to one). `α` pin width.
`E` nominal energy of ray y. `C` rate cap. `η` error. -/
structure Sound.Right (L : Sound G A) (m : Micro) (y : Echo G A)
    (E h ρ α M C η : ℝ) : Prop where
  diff_nonneg : 0 ≤ L.diff
  diff_cap : L.diff ≤ C*M
  gain : M*α ≤ (1+α)*L.gain
  norm {s} : s ∈ Set.Icc 0 2 →
    |workerClock m * dist 0 (L.trip s)^2 -
      (E-(1-ρ^2)*L.diff) * (s*h)^2| ≤ η*h^2
  metric {s} : s ∈ Set.Icc 0 2 →
    workerClock m * dist (L.trip s) (L.trip 2)^2 ≤
      (E-(1-ρ^2)*L.diff) * ((s-2)*h)^2 + η*h^2
  guard :
    (E-(1-ρ)*L.diff)*(2*h) - η*h ≤ workerClock m * y.cash (L.trip 2)

/-- Fee offer to one customer. -/
def Sound.Asks (L : Sound G A) (m : Micro) (E h ρ α η : ℝ) (x : Echo G A)
    (price : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (1-α) (1+α),
    |workerClock m * x.cash (L.trip s) -
      (s * L.rebate E h ρ + price)| ≤ η*h

/-- Conditions on the band width and cooling ratio. -/
structure Hum (α ρ C ε : ℝ) : Prop where
  αpos : 0 < α
  εpos : 0 < ε
  εle : ε ≤ 1
  narrow : 10^9 * α * (1+C) ≤ ε^2
  Cpos : 0 ≤ C
  ratio : ρ ∈ Set.Icc 0 1
  fast : 1 - ρ ≤ 32*α

/-- Conditions on all the parameters. -/
structure Brew (B u h E η α ρ M C ε : ℝ) : Prop extends Hum α ρ C ε where
  big : Big B
  hpos : 0 < h
  duration : h ∈ Set.Icc (u/B) (B*u)
  cost : E ≤ B^2
  error : η ≤ 1/B^100
  heavy : 1/B ≤ M
  pitch : B ^ (-0.05 : ℝ) ≤ α*ε

namespace Sound

variable {ι : Type} [Fintype ι] {a : ι → Lab K}
  (p : Lab.Parts A a) (l : ∀ i, Sound G (a i))

def ensemble : Sound G A where
  diff := ∑ i, (l i).diff
  gain := ∑ i, (l i).gain
  trip s := tensPi p (fun i => (l i).trip s)

lemma right {y : ∀ i, Echo G (a i)}
    {E M η : ι → ℝ} {h ρ α C : ℝ}
    (hl : ∀ i, (l i).Right m (y i) (E i) h ρ α (M i) C (η i)) :
    (ensemble p l).Right m (.pi p y) (∑ i, E i) h ρ α (∑ i, M i) C (∑ i, η i) := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => (hl i).diff_nonneg)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hl i).diff_cap
  · dsimp [ensemble]
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hl i).gain
  · intro s hs
    dsimp only [ensemble]
    rw [← tensPi_zero p,dist_tensPi]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => (hl i).norm hs)
  · intro s hs
    dsimp only [ensemble]
    rw [dist_tensPi]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (hl i).metric hs
  · dsimp only [ensemble]
    rw [RayBeam.cash_pi]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (hl i).guard

lemma asks {x : ∀ i, Echo G (a i)}
    {E η price : ι → ℝ} {h ρ α : ℝ}
    (hl : ∀ i, (l i).Asks m (E i) h ρ α (η i) (x i) (price i)) :
    (ensemble p l).Asks m (∑ i, E i) h ρ α (∑ i, η i) (.pi p x) (∑ i, price i) := by
  intro s hs
  dsimp only [rebate, ensemble]
  rw [RayBeam.cash_pi]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul, ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hl i _ hs)

end Sound
end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
