module

public import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordering a Taylor coefficient array

Following Main §`moves`, index the columns (apart from the first) of the
encoding's Taylor matrix by monomials of degree less than `s`. Assign to such a
column its block number `s - degree`, leaving block zero for the very first
column.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

/-- Exponents for terms in `r` variables. -/
abbrev Multi (r : ℕ) := Fin r →₀ ℕ

/-- An indexing of the Taylor coefficients in decreasing degree order. -/
structure JetIndex (s r d : ℕ) where
  power : Fin d → Multi r
  lt (j) : (power j).degree < s
  anti : Antitone (fun j ↦ (power j).degree)
  inj : Function.Injective power
  cover (u : Multi r) : u.degree < s → ∃ j, power j = u

theorem jetIndex_exists (s r : ℕ) : ∃ d, Nonempty (JetIndex s r d) := by
  let T : Set (Multi r) := {u | u.degree < s}
  let : Fintype T := (Finsupp.finite_of_degree_lt s).fintype
  let e := (Fintype.equivFin T).symm
  let f i := OrderDual.toDual (e i).val.degree
  let p := (Tuple.sort f).trans e
  refine ⟨_, ⟨⟨fun i ↦ (p i).val, fun i ↦ (p i).property, ?_, ?_, ?_⟩⟩⟩
  · exact Tuple.monotone_sort f
  · exact Subtype.val_injective.comp p.injective
  · intro u hu
    exact ⟨p.symm ⟨u, hu⟩, congrArg Subtype.val (p.apply_symm_apply _)⟩

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)

/-- Degreeing of matrix indices, i.e., assignment to blocks. -/
def wt : Fin (d + 1) → Fin (s + 1) :=
  Fin.cases 0 (fun j ↦ ⟨s - (J.power j).degree, by omega⟩)

@[simp] theorem wt_zero : J.wt 0 = 0 := rfl

@[simp] theorem val_wt_succ (j : Fin d) :
    (J.wt j.succ).val = s - (J.power j).degree := by simp [wt]

theorem monotone_wt : Monotone J.wt := by
  refine Fin.cases (fun i _ ↦ by simp) (fun i ↦ ?_)
  refine Fin.cases ?_ (fun j hij ↦ ?_)
  · simp
  rw [Fin.le_def, J.val_wt_succ, J.val_wt_succ]
  exact Nat.sub_le_sub_left (J.anti (Fin.succ_le_succ_iff.mp hij)) s

theorem wt_onto [NeZero r] : Function.Surjective J.wt := by
  refine Fin.cases ⟨0, rfl⟩ fun i ↦ ?_
  let u : Multi r := Finsupp.single 0 (s - i.val - 1)
  have deg : u.degree = s - i.val - 1 := Finsupp.degree_single ..
  obtain ⟨j, hj⟩ := J.cover u (by omega)
  refine ⟨j.succ, Fin.ext ?_⟩
  rw [J.val_wt_succ, hj, deg, Fin.val_succ]
  omega

include J in
theorem le [NeZero r] : s ≤ d := by
  simpa using Fintype.card_le_of_surjective _ J.wt_onto

/-- The center column is the constant coefficient. -/
theorem power_eq_zero_iff (j : Fin d) :
    J.power j = 0 ↔ j.succ = Fin.last d := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    have hs := J.lt j
    obtain ⟨k, hk⟩ := J.cover 0 (by simp; omega)
    have hl : J.power (Fin.last d) = 0 := by
      simpa [hk, Finsupp.degree_eq_zero_iff] using J.anti (Fin.le_last k)
    rw [← hl, J.inj.eq_iff, ← Fin.succ_inj]
    rfl

/-- An earlier exponent cannot be dominated by a later one. -/
theorem not_power_le {i j : Fin d} (h : i < j) : ¬ J.power i ≤ J.power j := by
  intro hij
  obtain ⟨u, hu⟩ := exists_add_of_le hij
  have deg : u.degree = 0 := by
    simpa [hu] using J.anti h.le
  rw [Finsupp.degree_eq_zero_iff] at deg
  rw [deg, add_zero] at hu
  exact h.ne' (J.inj hu)

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
