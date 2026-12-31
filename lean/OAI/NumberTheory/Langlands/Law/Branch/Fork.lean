module

public import OAI.NumberTheory.Langlands.Law.Branch.Address
public import OAI.NumberTheory.Langlands.NFlag.Variance

/-!
# Binary discrepancies control sign motion

Isolate an entry by grading with one level reversed. This yields directly
the score-loss estimate with those heads (instead of using the integral
projection loss explicitly). Changing back costs at most a multiple of the
distance between the two gradings. A remaining trace correction is
controlled in aggregate by switch variance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Branch

open Finset NFlag Real

/-- Rademacher sign. -/
def polarity {n : ℕ} (j : Fin n) (y : Leaves n) : ℝ := if y j then -1 else 1

section

variable {n : ℕ} (j : Fin n)

theorem polarity_toggle (y) : polarity j (toggle j y) = - polarity j y := by
  simp only [polarity, toggle_bit]
  cases y j <;> simp

theorem sum_reindexed (f : Leaves n → ℝ) (h : ∀ y, f (toggle j y) = - f y) :
    ∑ y, f y = 0 := by
  have s := Equiv.sum_comp (toggle j) f
  simp_rw [h, sum_neg_distrib] at s
  linarith only [s]

theorem polarity_moment (i) :
    ∑ y, polarity j y * polarity i y =
      if j = i then (Fintype.card (Leaves n) : ℝ) else 0 := by
  split
  · next he =>
      subst i
      have h (y) : polarity j y * polarity j y = 1 := by
        unfold polarity
        split <;> norm_num
      simp [h]
  · next h =>
      apply sum_reindexed j
      intro y
      rw [polarity_toggle]
      rw [neg_mul]
      rw [show polarity i (toggle j y) = polarity i y by simp [polarity,toggle_apply,Ne.symm h]]

theorem sum_polarity_sq :
    ∑ y : Leaves n, (∑ j, polarity j y)^2 = Fintype.card (Leaves n) * (n : ℝ) := by
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  rw [mul_comm _ (n : ℝ)]
  have h (j) : ∑ y : Leaves n, ∑ i, polarity j y * polarity i y =
      (Fintype.card (Leaves n) : ℝ) := by
    rw [sum_comm]
    simp [polarity_moment]
  simp [h]

end

variable {A : Ac} [Abel A] [Measured A] {V : A} {n m : ℕ}

private theorem pair_bound {F G F' G' : NFlag m (Sb V)} (u : IsoA V V)
    {d : ℕ} (h : Loss (aid V) F' G' d) (hu : Loss u.hom F' G' d) :
    max (F.d1 (F.along u)) (G.d1 (G.along u)) ≤
      2 * (G.tr - F.tr) + 4 * d * len A V + 4 * (F.d1 F' + G.d1 G') := by
  have along (X Y : NFlag m (Sb V)) :
      (X.along u).d1 (Y.along u) = X.d1 Y := by simpa using (X.pairScale_along Y u).d1
  have a : F'.d1 G' ≤ G'.tr - F'.tr + len A V * (2*d) := by
    rw [← mass_sb_top]
    exact d1_le _ _ _ fun i => Mor.sends_aid_iff.mp (h i)
  have b : (F'.along u).d1 G' ≤ G'.tr - F'.tr + len A V * (2*d) := by
    rw [← mass_sb_top, ← one_mul F'.tr, ← (F'.pairScale_along F' u).tr]
    exact d1_le _ _ _ fun i => Mor.sends_iff_push.mp (hu i)
  let t := F.d1 G + (F.along u).d1 G
  have left : F.d1 (F.along u) ≤ t := by
    rw [show t = F.d1 G + G.d1 (F.along u) by rw [d1_comm G]]
    exact d1_triangle ..
  have right : G.d1 (G.along u) ≤ t := by
    exact (d1_triangle G (F.along u) _).trans_eq (by rw [along, d1_comm G, add_comm])
  refine (max_le left right).trans ?_
  unfold t
  have e := tr_sub_le_d1 G' G
  rw [d1_comm] at e
  have l := d1_triangle (F.along u) (F'.along u) G'
  rw [along] at l
  linarith only [a,b,e,l,tr_sub_le_d1 F F', d1_comm G G',
    d1_triangle F F' G', d1_triangle F G' G, d1_triangle (F.along u) G' G]

variable (B : NFlag m (Sb (copies (Leaves n) V)))

def discrepancy (j : Fin n) : ℝ :=
  ∑ y, (B.head (order n) y).d1 (B.head (flipped j) y)

private theorem correction (hp : 0 < len A V) :
    ∑ j, ∑ y, (B.head (order n) y).tr * polarity j y ≤
      √n * len A (copies (Leaves n) V) * B.switchRms := by
  rw [sum_comm, len_copies, ← mul_assoc]
  simp_rw [← mul_sum]
  apply covariance_bound B hp _ _ _ (sqrt_nonneg _)
  · rw [sum_polarity_sq, Real.sq_sqrt (by positivity)]
  · rw [sum_comm]
    exact sum_eq_zero (fun j _ => sum_reindexed j _ (polarity_toggle j))


/-- Matrix of upper corners on the tree. The entries can be arrows
or blocks. -/
def wing {G : Type*} [AddCommMonoid G] (p : Fin n → G)
    (z y : Leaves n) : G :=
  ∑ j : Fin n, if y j = true ∧ toggle j y = z then p j else 0

def wingMap (p : Fin n → Mor V V) :
    Mor (copies (Leaves n) V) (copies (Leaves n) V) :=
  bipro.matrix (wing p)



omit [Measured A] in
theorem wing_head {p : Fin n → Mor V V} {d : ℕ}
    (h : Loss (wingMap p) B B d) {j} {y : Leaves n} (hy : y j = true) :
    Loss (p j) (B.head (flipped j) y) (B.head (flipped j) (toggle j y)) d := by
  let o := flipped j
  have ref (x) : o.le x x := o.le_refl _
  have e : bipro.entry (wingMap p) (toggle j y) y = p j := by
    rw [wingMap, bipro.entry_matrix, wing, sum_eq_single_of_mem j (mem_univ _)]
    · simp [hy]
    · intro k _ ne
      apply ite_eq_right
      rintro ⟨hk,he⟩
      exact ne (toggle_isolated hy k hk (ref _) (by rw [he]; exact ref _)).1
  rw [← e]
  apply h.head_entry
  intro x z hx hz ne
  rw [wingMap, bipro.entry_matrix, wing]
  apply sum_eq_zero
  intro k _
  apply ite_eq_right
  rintro ⟨hk,rfl⟩
  obtain ⟨rfl,rfl⟩ := toggle_isolated hy k hk hx hz
  exact ne rfl

theorem fork_le (hp : 0 < len A V)
    {d : ℕ} (u : Fin n → IsoA V V)
    (h : Loss (wingMap (fun _ => aid V)) B B d)
    (hu : Loss (wingMap (fun j => (u j).hom)) B B d) :
    ∑ y, ∑ j, (B.head (order n) y).d1 ((B.head (order n) y).along (u j)) ≤
      (4 * √n * B.switchRms + 4 * n * d) * len A (copies (Leaves n) V)
        + 8 * ∑ j, discrepancy B j := by
  let H := B.head (order n)
  let s j y := (H y).d1 ((H y).along (u j))
  let diff j y := (H y).d1 (B.head (flipped j) y)
  let g j y := 2 * ((H y).tr * polarity j y) + 2*d*len A V + 4 * diff j y
  have pair (j y) (hy : y j = true) :
      max (s j y) (s j (toggle j y)) ≤ g j y + g j (toggle j y) := by
    apply (pair_bound (u j) (wing_head B h hy) (wing_head B hu hy)).trans_eq
    unfold g diff
    rw [polarity_toggle, show polarity j y = -1 by simp [polarity,hy]]
    ring
  have allY (j y) : s j y ≤ g j y + g j (toggle j y) := by
    cases hy : y j
    · rw [add_comm]
      simpa using le_of_max_le_right (pair j (toggle j y) (by simp [hy]))
    · exact le_of_max_le_left (pair j y hy)
  have allJ (j) : ∑ y, s j y ≤ 2 * ∑ y, g j y := by
    refine (sum_le_sum (fun y _ => allY j y)).trans_eq ?_
    rw [sum_add_distrib, Equiv.sum_comp, two_mul]
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => allJ j)).trans ?_
  simp only [g, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin]
  have c := correction B hp
  rw [len_copies] at c ⊢
  dsimp only [diff,H,discrepancy]
  linarith only [c]

end OAI.NumberTheory.Langlands.Law.Branch

