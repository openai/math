module
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.Linarith

/-!
# Budgets

Raw length sequences modulo infinitesimal error along an ultrafilter.
We allow unlimited costs when doing additive arithmetic; e.g., this
avoids having to check that intermediate charges are finite while
telescoping.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Filter
open scoped Topology

variable {I : Type} (U : UFrame I)

/-- Infinitesimal costs. -/
def tiny : Submodule ℝ (I → ℝ) where
  carrier := {x | Tendsto x U.f (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {x y} hx hy := by simpa only [add_zero] using! Tendsto.add hx hy
  smul_mem' c x hx := by simpa only [mul_zero] using! Tendsto.const_mul c hx

/-- Costs modulo tiny (an ordered vector space). -/
def Bud := (I → ℝ) ⧸ tiny U

instance : AddCommGroup (Bud U) := inferInstanceAs (AddCommGroup (_ ⧸ tiny U))
instance : Module ℝ (Bud U) := inferInstanceAs (Module ℝ (_ ⧸ tiny U))

namespace Bud

def lot : (I → ℝ) →ₗ[ℝ] Bud U := (tiny U).mkQ

def bill : ℝ →ₗ[ℝ] Bud U := (lot U).comp (LinearMap.pi fun _ => LinearMap.id)


theorem lot_surj : Function.Surjective (lot U) := (tiny U).mkQ_surjective

@[simp] theorem lot_const (x : ℝ) : lot U (fun _ => x) = bill U x := rfl

variable {U} {x y : I → ℝ}

theorem lot_eq : lot U x = lot U y ↔ Tendsto (fun i => x i - y i) U.f (𝓝 0) :=
  Submodule.Quotient.eq (tiny U)

theorem lot_eq_bill (r : ℝ) : lot U x = bill U r ↔ Tendsto x U.f (𝓝 r) := by
  rw [← lot_const, lot_eq]
  constructor
  · intro h
    simpa using h.add_const r
  · intro h
    simpa using h.sub_const r

theorem lot_congr (h : x =ᶠ[U.f] y) : lot U x = lot U y :=
  lot_eq.mpr (tendsto_const_nhds.congr' (h.mono fun _ hi => by simp [hi]))

instance : LE (Bud U) :=
  ⟨fun a b => ∃ x y, lot U x = a ∧ lot U y = b ∧ ∀ᶠ i in U.f, x i ≤ y i⟩

theorem lot_mono (h : ∀ᶠ i in U.f, x i ≤ y i) : lot U x ≤ lot U y :=
  ⟨_,_,rfl,rfl,h⟩

theorem lot_le :
    lot U x ≤ lot U y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, x i ≤ y i + ε := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩ ε hε
    filter_upwards [h, (lot_eq.mp ha.symm).eventually_le_const (half_pos hε),
      (lot_eq.mp hb).eventually_le_const (half_pos hε)] with i hi hi' hi''
    linarith
  · intro h
    have : lot U y = lot U (fun i => max (x i) (y i)) := by
      symm
      rw [lot_eq, Metric.tendsto_nhds]
      intro ε he
      filter_upwards [h _ (half_pos he)] with i hi
      rw [Real.dist_eq, abs_lt]
      cases max_choice (x i) (y i) <;> constructor <;> linarith [le_max_right (x i) (y i)]
    rw [this]
    exact lot_mono (.of_forall fun _ => le_max_left _ _)

open Classical in
instance : LinearOrder (Bud U) where
  le := (· ≤ ·)
  le_refl a := by
    obtain ⟨x,rfl⟩ := lot_surj U a
    exact lot_mono (.of_forall fun _ => le_rfl)
  le_trans a b c := by
    obtain ⟨x,rfl⟩ := lot_surj U a
    obtain ⟨y,rfl⟩ := lot_surj U b
    obtain ⟨z,rfl⟩ := lot_surj U c
    rw [lot_le, lot_le, lot_le]
    intro h k ε he
    filter_upwards [h _ (half_pos he), k _ (half_pos he)] with i hi ki
    linarith
  le_antisymm a b := by
    obtain ⟨x,rfl⟩ := lot_surj U a
    obtain ⟨y,rfl⟩ := lot_surj U b
    rw [lot_le, lot_le, lot_eq, Metric.tendsto_nhds]
    intro h k ε he
    filter_upwards [h _ (half_pos he), k _ (half_pos he)] with i hi ki
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  le_total a b := by
    obtain ⟨x,rfl⟩ := lot_surj U a
    obtain ⟨y,rfl⟩ := lot_surj U b
    exact (Ultrafilter.eventually_or.mp (.of_forall fun i => le_total (x i) (y i))).imp
      lot_mono lot_mono
  toDecidableLE := inferInstance

instance : IsOrderedAddMonoid (Bud U) where
  add_le_add_left a b h c := by
    obtain ⟨x,y,rfl,rfl,h⟩ := h
    obtain ⟨z,rfl⟩ := lot_surj U c
    rw [← map_add, ← map_add]
    exact lot_mono (h.mono fun i hi => add_le_add_left hi (z i))

instance : PosSMulMono ℝ (Bud U) where
  smul_le_smul_of_nonneg_left c hc a b h := by
    obtain ⟨x,y,rfl,rfl,h⟩ := h
    rw [← map_smul, ← map_smul]
    exact lot_mono (h.mono fun _ hi => mul_le_mul_of_nonneg_left hi hc)

@[simp] theorem bill_le {s t : ℝ} : bill U s ≤ bill U t ↔ s ≤ t := by
  rw [← lot_const, ← lot_const, lot_le]
  simpa using (show s ≤ t ↔ _ from le_iff_forall_pos_le_add).symm

theorem mono_bill : Monotone (bill U) := fun _ _ => bill_le.mpr

@[simp] theorem bill_lt {s t : ℝ} : bill U s < bill U t ↔ s < t :=
  not_le.symm.trans ((not_congr bill_le).trans not_le)

theorem le_of_bill {a b : Bud U}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + bill U ε) : a ≤ b := by
  obtain ⟨x,rfl⟩ := lot_surj U a
  obtain ⟨y,rfl⟩ := lot_surj U b
  rw [lot_le]
  intro ε he
  specialize h _ (half_pos he)
  rw [← lot_const, ← map_add, lot_le] at h
  filter_upwards [h _ (half_pos he)] with i hi
  simp only [Pi.add_apply] at hi
  linarith

theorem tiny_lt (h : lot U x < lot U y) : ∀ᶠ i in U.f, x i < y i := by
  apply (U.ultra.eventually_or.mp (.of_forall fun i => lt_or_ge (x i) (y i))).resolve_right
  exact fun h' => h.not_ge (lot_mono h')

/-- Multiplying a negligible cost by a convergent rank preserves negligibility. -/
theorem negligible_mul {z : I → ℝ} {r : ℝ}
    (hx : lot U x = 0) (hz : lot U z = bill U r) :
    lot U (fun i => x i * z i) = 0 := by
  rw [lot_eq_bill] at hz
  rw [← map_zero (bill U), lot_eq_bill] at hx ⊢
  simpa using hx.mul hz


theorem lot_add : lot U (fun i => x i + y i) = lot U x + lot U y :=
  map_add (lot U) x y

theorem lot_sub : lot U (fun i => x i - y i) = lot U x - lot U y :=
  map_sub (lot U) x y

theorem lot_smul (r : ℝ) : lot U (fun i => r * x i) = r • lot U x :=
  map_smul (lot U) r x

theorem lot_zero : lot U (fun _ => (0 : ℝ)) = 0 :=
  map_zero (lot U)

theorem lot_sum {J : Type*} (s : Finset J) (f : J → I → ℝ) :
    lot U (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, lot U (f j) := by
  rw [← map_sum]
  simp [← Finset.sum_apply]

theorem smul_bill (a b : ℝ) : a • bill U b = bill U (a*b) :=
  (map_smul (bill U) a b).symm

end Bud
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
