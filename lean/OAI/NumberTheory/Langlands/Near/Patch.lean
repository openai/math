module

public import OAI.NumberTheory.Langlands.Near.Dream

/-!
# Small-error estimates and iteration
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

variable {E : Type*} [NormedRing E]

lemma small_mul {x y : E} (hx : ‖x‖ ≤ 1) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

lemma mul_small {x y : E} (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ ‖x‖ :=
  (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hy)

section
variable [IsUltrametricDist E]

lemma patch [CompleteSpace E] (o : ‖(1:E)‖ ≤ 1) (A : Subring E)
    (c : IsClosed (A : Set E)) {x : E} (hx : x ∈ A) (d : ‖x-1‖ < 1) :
    ∃ y ∈ A, y*x = 1 ∧ x*y = 1 ∧ ‖y‖ ≤ 1 ∧ ‖y-1‖ ≤ ‖x-1‖ := by
  let : CompleteSpace A := c.completeSpace_coe
  let a : A := ⟨x,hx⟩
  let u := Units.oneSub (1-a) (by rw [norm_sub_rev]; exact d)
  have vu : u.val = a := sub_sub_cancel _ _
  let y : E := u.inv.val
  have l : y*x = 1 := congrArg Subtype.val (show u.inv*a = 1 by
    rw [← vu]; exact u.inv_val)
  have r : x*y = 1 := congrArg Subtype.val (show a*u.inv = 1 by
    rw [← vu]; exact u.val_inv)
  have b : ‖y-1‖ ≤ ‖y‖ * ‖x-1‖ := by
    rw [norm_sub_rev]
    simpa [mul_sub,l] using norm_mul_le y (x-1)
  have by' : ‖y‖ ≤ 1 := by
    by_contra! h
    have yp := zero_lt_one.trans h
    have q := NA.add_lt
      (b.trans_lt (mul_lt_of_lt_one_right yp d)) (o.trans_lt h)
    simp at q
  exact ⟨y,u.inv.property,l,r,by',b.trans (mul_le_of_le_one_left (norm_nonneg _) by')⟩

end

open Filter Topology

section
variable {M : Type*} [NormedAddCommGroup M] [IsUltrametricDist M] [CompleteSpace M]

/-- Solve a closed condition by iterative improvement with geometric decay. -/
lemma patch_limit {q C r : ℝ} (q0 : 0 < q) (q1 : q < 1) (r0 : 0 ≤ r) (C0 : 0 ≤ C)
    (P : ℝ → M → Prop) (cl : IsClosed {z : ℝ × M | P z.1 z.2})
    {a : M} (ha : P r a)
    (step : ∀ s : ℝ, 0 < s → ∀ x, P s x → ∃ y, P (s*q) y ∧ ‖y-x‖ ≤ C*s) :
    ∃ b, P 0 b ∧ ‖b-a‖ ≤ C*r := by
  rcases r0.eq_or_lt with h|h
  · subst r; exact ⟨a,ha,by simp⟩
  let M' (n) := {x // P (r*q^n) x}
  have next (n : ℕ) (x : M' n) : ∃ y : M' (n+1), ‖y.val-x.val‖ ≤ C*r*q^n := by
    obtain ⟨y,h,d⟩ := step _ (by positivity) x.val x.property
    exact ⟨⟨y,by rwa [pow_succ,← mul_assoc]⟩, d.trans_eq (mul_assoc ..).symm⟩
  choose f hf using next
  let u : ∀ n, M' n := Nat.rec ⟨a,by simpa using ha⟩ f
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete (u := fun n => (u n).val)
    (cauchySeq_of_le_geometric q (C*r) q1 fun n => by
      rw [dist_comm,dist_eq_norm]
      exact hf n (u n))
  have t : Tendsto (fun n => r*q^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).const_mul r
  refine ⟨b,without_expected_type cl.mem_of_tendsto (t.prodMk_nhds hb)
    (.of_forall fun n => (u n).property),?_⟩
  refine le_of_tendsto' ((hb.sub tendsto_const_nhds).norm) fun n => ?_
  induction n with
  | zero => change ‖a-a‖ ≤ _; rw [sub_self,norm_zero]; positivity
  | succ n ih =>
    exact NA.sub_trans_le ((hf n (u n)).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ q0.le q1.le))) ih

end

end OAI.NumberTheory.Langlands.Near
