module

public import OAI.Yamabe.Monopole.GaugeAxis
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

namespace OAI

/-! The charge lattice consists of integer triples extended by zero on the circle factor. -/

@[expose] public section
noncomputable section

namespace Yamabe.Clutching
open Monopole

def ofTriple (n : Fin 3 → ℤ) : Node → ℝ
  | some i => n i
  | none => 0

@[simp] theorem ofTriple_some (n) (i) : ofTriple n (some i) = n i := rfl
@[simp] theorem ofTriple_none (n) : ofTriple n none = 0 := rfl

@[simp] theorem ofTriple_le {m n} : ofTriple m ≤ ofTriple n ↔ m ≤ n :=
  ⟨fun h i => Int.cast_le.mp (show (m i : ℝ) ≤ _ from h (some i)), fun h i => by
    cases i with
    | none => exact le_rfl
    | some j => simpa using h j⟩

@[simp] theorem ofTriple_lt {m n} : ofTriple m < ofTriple n ↔ m < n := by
  rw [lt_iff_le_not_ge, ofTriple_le, ofTriple_le, ← lt_iff_le_not_ge]

@[simp] theorem ofTriple_inj {m n} : ofTriple m = ofTriple n ↔ m = n := by
  rw [le_antisymm_iff, ofTriple_le, ofTriple_le, ← le_antisymm_iff]

theorem ofTriple_injective : Function.Injective ofTriple := fun _ _ => ofTriple_inj.mp

/-- Real node vectors of the form (three integers, zero circle charge). -/
def chargeLattice (k : Node → ℝ) : Prop :=
  k none = 0 ∧ ∀ i, ∃ n : ℤ, k i = n

theorem chargeLattice_ofTriple (n) : chargeLattice (ofTriple n) := by
  refine ⟨rfl, ?_⟩
  rintro (_ | i)
  · exact ⟨0, by simp⟩
  · exact ⟨n i, rfl⟩

theorem chargeLattice_iff {k} : chargeLattice k ↔ ∃ n, k = ofTriple n := by
  constructor
  · rintro ⟨hz, hk⟩
    refine ⟨fun i => (hk (some i)).choose, ?_⟩
    ext (_ | i)
    · exact hz
    · exact (hk (some i)).choose_spec
  · rintro ⟨n, rfl⟩
    exact chargeLattice_ofTriple n

def targetIntegers : Node → ℤ
  | some _ => -1
  | none => 0

def targetCharges : Fin 3 → ℤ := fun _ => -1
def target : Node → ℝ := ofTriple targetCharges

@[simp] theorem targetIntegers_some (i) : targetIntegers (some i) = -1 := rfl
@[simp] theorem targetIntegers_none : targetIntegers none = 0 := rfl
@[simp] theorem targetCharges_apply (i) : targetCharges i = -1 := rfl
theorem ofTriple_targetCharges : ofTriple targetCharges = target := rfl
@[simp] theorem target_some (i) : target (some i) = -1 := by simp [target]
@[simp] theorem target_none : target none = 0 := rfl
theorem target_cast (i) : target i = targetIntegers i := by cases i <;> simp

theorem chargeLattice_target : chargeLattice target := chargeLattice_ofTriple _

@[simp] theorem ofTriple_le_target {m} : ofTriple m ≤ target ↔ m ≤ targetCharges :=
  ofTriple_le
@[simp] theorem ofTriple_lt_target {m} : ofTriple m < target ↔ m < targetCharges :=
  ofTriple_lt

theorem negative_of_le_target {k} (hk : k ≤ target) (i) : k (some i) < 0 :=
  lt_of_le_of_lt (hk _) (by simp)

theorem chargeLattice.le_of_lt_add_one {k k'} (hk : chargeLattice k) (hk' : chargeLattice k')
    {i} (h : k i < k' i + 1) : k i ≤ k' i := by
  obtain ⟨n, hn⟩ := hk.2 i
  obtain ⟨n', hn'⟩ := hk'.2 i
  rw [hn, hn'] at h ⊢
  exact Int.cast_le.mpr <| Int.lt_add_one_iff.mp (by exact_mod_cast h)

theorem finite_triple_range (lb ub : Node → ℝ) :
    {n | lb ≤ ofTriple n ∧ ofTriple n ≤ ub}.Finite := by
  classical
  refine (Set.finite_Icc (fun i => ⌈lb (some i)⌉) (fun i => ⌊ub (some i)⌋)).subset ?_
  rintro n ⟨hlo, hhi⟩
  exact ⟨fun i => Int.ceil_le.mpr (hlo (some i)), fun i => Int.le_floor.mpr (hhi (some i))⟩

theorem finite_charge_range (lb ub : Node → ℝ) :
    {k | chargeLattice k ∧ lb ≤ k ∧ k ≤ ub}.Finite := by
  refine ((finite_triple_range lb ub).image ofTriple).subset ?_
  rintro k ⟨hk, h⟩
  obtain ⟨n, rfl⟩ := chargeLattice_iff.mp hk
  exact ⟨n, h, rfl⟩

end Yamabe.Clutching

end

end

end OAI
