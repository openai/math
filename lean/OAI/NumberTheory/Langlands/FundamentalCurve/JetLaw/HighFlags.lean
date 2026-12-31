module

public import OAI.NumberTheory.Langlands.RankedBasic

import Mathlib.Tactic.Linarith

/-!
# An upper bound by a flag argument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

private theorem reach {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) (p : ℝ → Prop)
    (endpt : p b) (step : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b → y - x ≤ δ → p y → p x) :
    p 0 := by
  suffices ∀ (n : ℕ) x, 0 ≤ x → x ≤ b → b - x ≤ n * δ → p x from
    let ⟨n,hn⟩ := exists_nat_gt (b/δ)
    this n 0 le_rfl hb (by simpa using ((div_lt_iff₀ hδ).mp hn).le)
  intro n
  induction n with
  | zero =>
    intro x _ hx h
    rw [show x = b by push_cast at h; linarith]
    exact endpt
  | succ n ih =>
    intro x hx le h
    by_cases k : b - x ≤ δ
    · exact step _ _ hx le le_rfl k endpt
    · push_cast at h
      exact step _ (x+δ) hx (by linarith) (by linarith) (by linarith)
        (ih _ (by linarith) (by linarith) (by linarith))

variable {L M : Type*} [Lattice L] [Ranked L] [Lattice M] [Ranked M]

/-- Graded colength bound. The map `f` into a local window scales ranks by
`r` after quotient by the prefix `P`. Assume another quotient by `K` kills
the prefix in each age grade. Its colength over `f Z` is bounded by the
same scaling `r` times original colength. -/
theorem high_flags [BoundedOrder L] [OrderTop M]
    (f : L → M) (ft : f ⊤ = ⊤) (fs : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y)
    (P K : M) (r : ℝ)
    (suffix : ∀ X Y, gap (f X) (f Y ⊔ P) = r * gap X Y)
    (H : ℝ → L) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (h0 : H 0 = ⊤) (h1 : H b = ⊥)
    (step : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b → y - x ≤ δ →
      H y ≤ H x ∧ f (H x) ⊓ P ≤ f (H y) ⊔ K)
    (Z : L) :
    gap ⊤ (f Z ⊔ K) ≤ r * gap ⊤ Z := by
  have fm : Monotone f := fun X Y le =>
    sup_eq_right.mp ((fs X Y).symm.trans (congrArg f (sup_eq_right.mpr le)))
  rw [← ft, ← h0]
  apply reach hb hδ (fun x => gap (f (H x)) (f Z ⊔ K) ≤ r * gap (H x) Z)
  · rw [h1, gap_eq_zero.mpr (bot_le (a := Z)), mul_zero, gap_nonpos]
    exact le_sup_of_le_left (fm bot_le)
  intro x y hx hxy hy hδ' ih
  obtain ⟨le,hk⟩ := step x y hx hxy hy hδ'
  let J := H x ⊓ (H y ⊔ Z)
  have split : gap (H x) Z = gap (H x) J + gap (H y) Z := by
    have e : gap (H x) J = gap (H x) (H y ⊔ Z) := by
      rw [gap, inf_eq_right.mpr (show J ≤ H x from inf_le_left)]
      rfl
    rw [e, gap_eq, gap_eq, gap_eq, ← sup_assoc, sup_of_le_left le]
    linarith
  rw [split, mul_add, ← suffix]
  refine (gap_triangle _ (f (H y ⊔ Z) ⊔ K) _).trans (add_le_add ?_ (le_trans ?_ ih))
  · rw [sup_comm _ P, gap, gap]
    apply sub_le_sub_left
    apply rk_mono
    refine le_inf inf_le_left ?_
    rw [← inf_sup_assoc_of_le _ (fm (show J ≤ H x from inf_le_left))]
    exact sup_le (hk.trans (sup_le_sup_right (fm le_sup_left) _))
      (le_sup_of_le_left (fm inf_le_right))
  · rw [fs, sup_assoc, gap_eq, gap_eq, sup_assoc, sup_idem]

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
