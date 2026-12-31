module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Illuminated

/-!
Annual score ledgers

Pack annual witnesses, discharge total cost bound by selecting arbitrary
single samples. No selectors of a potentially empty packet are needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Topology

variable {I : Type}

namespace Score

universe u

/-- Upper-small score on each admissible member of a year's sample space. -/
def Tiny (U : UFrame I) (X : I → Type u)
    (P : ∀ i, X i → Prop) (fee u : ∀ i, X i → ℝ) :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in U.f, ∀ x, P i x → fee i x ≤ ε * u i x

variable {U : UFrame I} {X : I → Type u} {P : ∀ i, X i → Prop} {fee u : ∀ i, X i → ℝ}

theorem Tiny.of_pick
    (pop : ∀ i, Nonempty (X i))
    (pos : ∀ i x, 0 < u i x)
    (pick : ∀ x : ∀ i, X i, (∀ᶠ i in U.f, P i (x i)) →
      Tendsto (fun i => fee i (x i) / u i (x i)) U.f (𝓝 0)) :
    Tiny U X P fee u := by
  intro ε e
  by_contra h
  rw [← Ultrafilter.eventually_not] at h
  have a : ∀ᶠ i in U.f, ∃ x, P i x ∧ ¬ fee i x ≤ ε * u i x :=
    h.mono fun _ k => (not_forall.mp k).imp fun _ v => Classical.not_imp.mp v
  obtain ⟨x,q⟩ := U.eventually_exists.mp a
  obtain ⟨i,⟨_,n⟩,t⟩ := (q.and ((pick x (q.mono fun _ => And.left)).eventually
    (ge_mem_nhds e))).exists
  exact n ((div_le_iff₀ (pos ..)).mp t)

/-- Fee bound disbursed. This year's quantitative test makes use of
uniform tiny sample costs at one specific tolerance. -/
def Use (P : ∀ i, X i → Prop) (fee u : ∀ i, X i → ℝ) (cap : ℝ) (i : I) (d : ℝ) :=
  ∀ ε > (0 : ℝ), (∀ x, P i x → fee i x ≤ ε * u i x) → d ≤ ε * cap

theorem Tiny.total (h : Tiny U X P fee u)
    {d : I → ℝ} (nn : ∀ i, 0 ≤ d i) (cap)
    (bound : ∀ᶠ i in U.f, Use P fee u cap i (d i)) :
    Tendsto d U.f (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun _ t => .of_forall fun i => lt_of_lt_of_le t (nn i),?_⟩
  intro ε e
  have pos : 0 < |cap| + 1 := by positivity
  filter_upwards [bound,h _ (div_pos e pos)] with i b k
  apply lt_of_le_of_lt (b _ (div_pos e pos) k)
  rw [div_mul_eq_mul_div,div_lt_iff₀ pos]
  exact mul_lt_mul_of_pos_left (by linarith [le_abs_self cap]) e

theorem Use.of_sum {J : Type} [Fintype J] {cap : ℝ} {i} {d : ℝ}
    (sample : J → X i) {w : J → ℝ} (nn : ∀ j, 0 ≤ w j)
    (ad : ∀ j, P i (sample j))
    (budget : ∑ j, w j * u i (sample j) ≤ cap)
    (fee_le : d ≤ ∑ j, fee i (sample j) * w j) :
    Use P fee u cap i d := by
  intro ε e b
  apply le_trans fee_le
  apply le_trans _ (mul_le_mul_of_nonneg_left budget e.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm (w j), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b _ (ad j)) (nn j)

end Score

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
