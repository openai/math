module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Paths

/-!
# Gates varying by site
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

open Presentation
open scoped BigOperators Matrix.Norms.L2Operator

abbrev Spot (F : ThermalInput) (n : ℕ) := Σ i : F.ι, Site F n i

variable {F : ThermalInput} {n : ℕ} {A : Type} [Finite A] [Nonempty A]

abbrev spot {X : Safe F.b.arch} (z : Lane F n X) : Spot F n := ⟨z.1,z.2.2⟩

abbrev slot (z : Lane F n (F.page n A)) : Spot F n × A := (spot z,z.2.1 z.2.2)

variable (F n) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]

def localize {F : ThermalInput} {n : ℕ} {Q : Type} (g : Spot F n → A → Q)
    (z : Lane F n (F.page n A)) : Q := g (slot z).1 (slot z).2

abbrev verse {F : ThermalInput} {n : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    {X : Safe F.b.arch} (z : Lane F n X → ℂ)
    (w : Spot F n → Q → ℂ) (v : Lane F n X) : ComplexGL Q :=
  wave (fun q => F.k * (z v * w (spot v) q))

def once {F : ThermalInput} {n : ℕ} {Q : Type} [One Q] {X : Safe F.b.arch}
    (s : ∀ i, X i → Site F n i) (g : ∀ i, X i → Q) (z : Lane F n X) :=
  if z.2.2 = s z.1 z.2.1 then g z.1 z.2.1 else 1

def Packed {Q : Type} [Fintype Q] [DecidableEq Q] (C : ℝ) (g : ComplexGL Q) :=
  ‖g.val‖ ≤ Real.exp C ∧ ‖(g⁻¹).val‖ ≤ Real.exp C

structure SiteGateBounds (A : Type) [Fintype A] [Nonempty A] : Prop where
  area (C : ℝ) (g : Spot F n → A → ComplexGL Q)
    (b : ∀ s a, Packed C (g s a)) :
    Light (mail (localize g)) ∧ peak (mail (localize g)) ≤ √(2^n) * C
  rms (z : Spot F n → A → ℂ) (w : Spot F n → Q → ℂ) (i) :
    drift (mail (verse (localize z) w)) i ≤ F.unit n * (√2 *
      √(𝔼 s : Site F n i, 𝔼 v : A × Q, ‖z ⟨i,s⟩ v.1 * w ⟨i,s⟩ v.2‖^2))
  modulus [Nontrivial Q] :
    ∃ w : Q → ℂ, CuspComparison.EvenList w ∧ (∀ q, ‖w q‖ ≤ 1) ∧ ∀ i,
      let g := song F n (fun _ (_ : A) q => 1 * w q) i
      ∃ x y, ‖g.val x x‖ < ‖g.val y y‖

structure Parts : Prop where
  bars (A : Type) [Fintype A] [Nonempty A] : SiteGateBounds F n Q A
  once {X : Safe F.b.arch} (C : ℝ) (s : ∀ i, X i → Site F n i) (g : ∀ i, X i → ComplexGL Q)
    (b : ∀ i x, Packed C (g i x)) :
    Light (mail (once s g)) ∧ peak (mail (once s g)) = 0
  rms {X : Safe F.b.arch} (z : Lane F n X → ℂ) (w : Spot F n → Q → ℂ)
    (sym : ∀ s, CuspComparison.EvenList (w s)) (i) :
    drift (mail (verse z w)) i ≤ F.unit n * (√2 *
      √(𝔼 x, 𝔼 s : Site F n i, 𝔼 q, ‖z ⟨i,x,s⟩ * w ⟨i,s⟩ q‖^2))

def Stripes : Prop :=
  ∀ (F : ThermalInput) [F.MatchedTemperature] (n : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q],
    Parts F n Q

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
