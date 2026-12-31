module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Basics on route and pose geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Cube PIT Supply

/-- Width or fee profile from a constant increment. -/
def rates {G : Type*} [AddCommMonoid G] {n : ℕ} (x u : G) (v : Vtx n) :=
  x + level v • u

lemma rates_edge {G : Type*} [AddCommMonoid G] {n : ℕ} (x u : G)
    {v t : Vtx n} (e : Edge v t) :
    rates x u t = rates x u v + u := by
  rw [rates, rates, e.level, add_smul, one_smul, add_assoc]


variable {I : Type} {M : Machine I} {n : ℕ}

variable {s : Station I} {x : Qty}

/-- Room to use a flight at a larger station. -/
structure AddRoom (s t : Station I) : Prop where
  eqU : s.U = t.U
  eqK : s.K = t.K
  subset : s.F ⊆ t.F

variable {t : Station I} {φ : Flight M n}

lemma Flight.Valid.enlarge (h : φ.Valid s x) (e : AddRoom s t) :
    φ.Valid t x := by
  cases s; cases t
  obtain ⟨rfl,rfl,s⟩ := e
  exact { h with setup := { h.setup with
    approaches := .const (h.setup.approaches.supports.mono s)
    usage := { h.setup.usage with fits := h.setup.usage.fits.mono fun _ h => h.enlarge s } } }

namespace Wage

open Filter
open scoped Topology

lemma nonneg_cost {a y m c} (ha : Swell M s x a y m c) : 0 ≤ c :=
  ge_of_tendsto ha.mass (.of_forall fun _ => mul_nonneg (weight_nonneg ..) (Scale.unit_pos ..).le)

variable [Serre.Available.{0}] {p : Lamps M}
variable {Z : Type}

/-- Pitch affordance: poses can take a stride. -/
def Stride {U : UFrame I} (w : Wage U p Z) (u : Qty) (g : ℚ) :=
  ∀ {x b}, w.pose x b → w.pose (x+u) (b+g)

section
variable {u : Qty} {b g : ℚ}

variable {U : UFrame I} {w : Wage U p Z}

lemma Stride.repeat_pose (h : w.Stride u g) (pose : w.pose x b) (j : ℕ) :
    w.pose (x + j • u) (b + j • g) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    simpa only [succ_nsmul, add_assoc] using h ih

end

variable {U : UFrame I}

/-- Basics for issuing pitches at a station. -/
structure Runway (w : Wage U p Z) (t : Station I) (pitch : Qty → ℚ → Prop) : Prop where
  stride {u g} : pitch u g → w.Stride u g
  support {u g} : pitch u g → t.F.supports u
  width {u g} : pitch u g → 0 ≤ u
  rate {u g} : pitch u g → 0 ≤ g

/-- Sweep margin: can approach the target fee by slightly
overpaying, with strides absorbing the lag. -/
def HeadStart (w : Wage U p Z) (pitch : Qty → ℚ → Prop) (d : ℕ) :=
  ∀ {x b}, w.pose x b → ∃ᶠ b' in 𝓝 b,
    ∃ y u g k, pitch u g ∧ w.pose y 0 ∧ x = y + k • u ∧ b' = k • g ∧ b ≤ (k-d) • g

/-- Invoice continuity at fixed width. -/
def Smooth (w : Wage U p Z) (fee : Qty → ℚ → Z → ℝ) :=
  ∀ x z, ContinuousOn (fun b => fee x b z) {b | w.pose x b}

end Wage
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
