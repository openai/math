module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Ceremony
public import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget

/-!
# Invoice caps at a fixed positive width label

The bound is uniform across all registers stocked at the same tariff.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Lab

namespace Invoice

variable {σ : Type} {L : Lab σ} {d : Direction L} {p : Invoice d}

theorem Eligible.charge (h : p.Eligible) {R : Register d} {D T}
    (v : R.Valid D T) : IsCharge (C := R.home.C.triCat)
      (fun X => p.read (fun s => R.pay s X)) := by
  intro X Y Z e
  simp only [read, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun i hi => congrArg ((p.weight i) * ·) ?_
  exact v.charge_pay (h i hi).sound e

theorem Eligible.cap (h : p.Eligible) (g : d.Valid) {y} (hy : L.Pos y) (T : Tariff) :
    ∃ k, 0 ≤ k ∧ ∀ (R : Register d) {D : ℕ}, R.Valid D T →
      R.home.Funds (d.old (ic y)) k (fun X => p.read (fun s => R.pay s X)) := by
  classical
  have : ∀ i ∈ p.s, ∃ k, 0 ≤ k ∧ ∀ (R : Register d) {D : ℕ}, R.Valid D T →
      R.home.Funds (d.old (ic y)) k (R.pay (p.script i)) := by
    intro i hi
    obtain ⟨t,r,c⟩ := (h i hi).reach g hy
    rw [Route.ic_of_zero g.zero]
    exact ⟨_, T.bill_nonneg t c.pos.le, fun _ _ v => v.funds c⟩
  choose! k n e using this
  refine ⟨∑ i ∈ p.s, ‖p.weight i‖ * k i,
    Finset.sum_nonneg (fun i hi => mul_nonneg (norm_nonneg _) (n i hi)), ?_⟩
  intro R D v X
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (e i hi R v X) (norm_nonneg _)

end Invoice
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
