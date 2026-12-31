module

public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Budget
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Tempo
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical

/-!
Absolute budget equivalence estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calendar

open Supply Filter
open scoped Topology

open Touchdown

/-- Same as Touchdown.pot, using design size alone. -/
def fund (n : ℕ) : ℝ := (n:ℝ)^2

theorem fund_nonneg (n) : 0 ≤ fund n := sq_nonneg _
theorem fund_pos {n} (h : 0 < n) : 0 < fund n :=
  sq_pos_of_pos (Nat.cast_pos.mpr h)

variable {I : Type} {U : UFrame I}

/-- Through a station's design index, fee/year forms a small-oh budget. -/
def Under (U : UFrame I) (n : I → ℕ) (expense : I → ℝ) :=
  Tendsto (fun i => expense i / fund (n i)) U.f (𝓝 0)

variable {n : I → ℕ} {c d : ℝ} {exp alt : I → ℝ}

theorem Under.via (h : Under U n alt) (g : Tendsto n U.f atTop)
    (k : ∀ᶠ i in U.f, 0 ≤ exp i ∧ exp i ≤ c * alt i + d) :
    Under U n exp :=
  cheaper (l := fun i => ⟨n i,0,∅⟩) g h k

theorem Under.mono (h : Under U n alt)
    (k : ∀ᶠ i in U.f, 0 ≤ exp i ∧ exp i ≤ alt i) :
    Under U n exp :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (k.mono fun _ t => div_nonneg t.1 (fund_nonneg _))
    (k.mono fun _ t => div_le_div_of_nonneg_right t.2 (fund_nonneg _))

theorem Under.add (h : Under U n exp) (g : Under U n alt) :
    Under U n (fun i => exp i + alt i) := by
  unfold Under
  simp only [add_div]
  simpa only [add_zero] using Tendsto.add h g

theorem under_zero : Under U n (fun _ => 0) := by
  unfold Under
  simp only [zero_div]
  exact tendsto_const_nhds

theorem Under.bounded (g : Tendsto n U.f atTop)
    (k : ∀ᶠ i in U.f, 0 ≤ exp i ∧ exp i ≤ c) :
    Under U n exp :=
  under_zero.via (c := 0) (d := c) g (by simpa using k)

theorem Under.squares (h : Under U n exp) (g : Tendsto n U.f atTop)
    {delta squares : I → ℝ}
    (small : Tendsto (fun i => fund (n i)*delta i) U.f (𝓝 0))
    (k : ∀ᶠ i in U.f, 0 ≤ squares i ∧ squares i ≤ exp i * delta i) :
    Tendsto squares U.f (𝓝 0) := by
  have t := Tendsto.mul h small
  rw [zero_mul] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (k.mono fun _ j => j.1)
  filter_upwards [k,g.eventually (eventually_gt_atTop 0)] with i j p
  rw [← mul_assoc,div_mul_cancel₀ _ (fund_pos p).ne']
  exact j.2

theorem thin_pos (n) : 0 < thin n := by unfold thin; positivity

theorem thin_sum {A : Tokens} {n} (h : A ⊆ Lane.history (n+1) n) :
    (A.card : ℝ) * thin n ≤ 1 := by
  have k : (A.card : ℝ) ≤
      ((n:ℝ)+1) * ((Lane.history (n+1) n).card+1:ℝ) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by simp))
    exact_mod_cast (Finset.card_le_card h).trans (Nat.le_succ _)
  unfold thin
  push_cast
  rw [← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr k

/-- Summed comparison to nominal fees for full budget.
The thin slack term lets old and new marker conventions add
$O(1)$ expense over the full inventory. -/
theorem compare {A : Tokens} {n} (h : A ⊆ Lane.history (n+1) n)
    {f : Token → ℝ} {d : ℝ} (p : 0 ≤ d)
    (k : ∀ t ∈ A, cost t ≤ f t ∧ f t ≤ c * cost t + d * thin n) :
    fee A ≤ ∑ t ∈ A, f t ∧ (∑ t ∈ A, f t) ≤ c * fee A + d := by
  refine ⟨Finset.sum_le_sum fun _ v => (k _ v).1, ?_⟩
  apply le_trans (Finset.sum_le_sum fun _ v => (k _ v).2)
  rw [fee,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,mul_left_comm (A.card:ℝ)]
  exact add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_left (thin_sum h) p)

theorem under_iff {A : I → Tokens} (g : Tendsto n U.f atTop)
    (k : ∀ᶠ i in U.f, fee (A i) ≤ exp i ∧ exp i ≤ c * fee (A i) + d) :
    Under U n (fun i => fee (A i)) ↔ Under U n exp :=
  ⟨fun h => h.via g (k.mono fun _ j => ⟨(fee_nonneg _).trans j.1,j.2⟩),
   fun h => h.mono (k.mono fun _ j => ⟨fee_nonneg _,j.1⟩)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Calendar
