module

public import OAI.NumberTheory.Langlands.Search.Lower

/-!
# Mesh consequence of threshold packing bounds

With certified masses and forecasts, the threshold inequalities of the form
obtained by `Packing.Scene.bound` yield both the size lower bound and the two-test
estimate, in terms of the forecast mean.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Packing

variable {ι S : Type} [Fintype ι] [CompleteLattice S] [Ranked S]

/-- A gap estimate with a common loss at all thresholds. Here `q` includes any
required slack on top of the forecast. -/
@[expose] public def Covers (P : S) (f : Score S) (m q : ι → ℝ) (loss : ℝ) : Prop :=
  ∀ t, ∑ i, (if q i < t then m i else 0) ≤ gap P (f.ge t) + loss

variable {P : S} {f g : Score S} {m q : ι → ℝ} {loss : ℝ}

private def charge (m q : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, m i * max (q i) t

private lemma charge_step (hm : ∀ i, 0 ≤ m i) (h : Covers P f m q loss)
    {x y : ℝ} (hxy : x ≤ y) :
    charge m q y - charge m q x ≤
      (y - x) * ((rk P + loss) - rk (P ⊓ f.ge y)) := by
  rw [add_sub_right_comm, ← gap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h y) (sub_nonneg.mpr hxy))
  rw [Finset.mul_sum, charge, charge, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, mul_comm (y - x)]
  split
  next hi =>
    exact mul_le_mul_of_nonneg_left (sub_le_sub (max_le hi.le le_rfl)
      (le_max_right _ _)) (hm i)
  next hi =>
    have hy := le_of_not_gt hi
    rw [max_eq_left hy, max_eq_left (hxy.trans hy), sub_self, mul_zero, zero_mul]

variable [CutOK S]

public lemma Covers.size (h : Covers P f m q loss) :
    ∑ i, m i ≤ rk P + loss := by
  obtain ⟨b, hb⟩ := Finite.bddAbove_range q
  obtain ⟨t, ht⟩ := exists_gt b
  calc
    _ = ∑ i, (if q i < t then m i else 0) := Finset.sum_congr rfl fun _ _ =>
      (ite_eq_left ((hb (Set.mem_range_self _)).trans_lt ht)).symm
    _ ≤ _ := (h t).trans (add_le_add (sub_le_self _ (rk_nonneg _)) le_rfl)

private lemma mesh (hm : ∀ i, 0 ≤ m i) (h : Covers P f m q loss)
    {l u : ℝ} (hlu : l ≤ u) {k : ℕ} (hk : 0 < k) :
    charge m q u - charge m q l ≤
      (u - l) * (rk P + loss) - rk P * cutSum P f l u k := by
  have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  let x (i : ℕ) := l + (u - l) * (i : ℝ) / k
  let d := (u - l) / (k : ℝ)
  have x0 : x 0 = l := by simp [x]
  have xk : x k = u := by
    unfold x
    rw [mul_div_cancel_right₀ _ hk', add_sub_cancel]
  have xd (i : ℕ) : x (i + 1) - x i = d := by
    unfold x d
    push_cast
    ring
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hlu) (by positivity)
  let y i := rk (P ⊓ f.ge (x (i + 1)))
  calc
    _ = ∑ i : Fin k, (charge m q (x (i.val + 1)) - charge m q (x i.val)) := by
      let z i := charge m q (x i)
      rw [← x0, ← xk]
      exact (Finset.sum_range_sub z k).symm.trans
        (Fin.sum_univ_eq_sum_range (fun i => z (i + 1) - z i) k).symm
    _ ≤ ∑ i : Fin k, d * ((rk P + loss) - y i.val) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi := sub_nonneg.mp (hd.trans_eq (xd i.val).symm)
      rw [← xd i.val]
      exact charge_step hm h hxi
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fin, mul_sub, ← mul_assoc,
        show d * k = u - l from div_mul_cancel₀ _ hk']
      apply sub_le_sub le_rfl
      rw [cutSum, mul_left_comm, Finset.mul_sum (a := rk P)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hd
      rw [show (i.val : ℝ) + 1 = ((i.val + 1 : ℕ) : ℝ) by simp]
      change rk P * (y i.val / rk P) ≤ _
      by_cases e : rk P = 0
      · rw [e, zero_mul]
        exact rk_nonneg _
      · rw [mul_div_cancel₀ _ e]

public lemma covers_mesh (hm : ∀ i, 0 ≤ m i)
    (hf : Covers P f m q loss) (hg : Covers P g m q loss)
    {l a u : ℝ} (hl : ∀ i, l ≤ q i)
    (hla : l ≤ a) (hau : a ≤ u) {k : ℕ} (hk : 0 < k) :
    rk P * (l + cutSum P f l a k + cutSum P g a u k) ≤
      (rk P - ∑ i, m i) * u + (∑ i, m i * q i) + (u - l) * loss := by
  have start : charge m q l = ∑ i, m i * q i :=
    Finset.sum_congr rfl fun i _ => by rw [max_eq_left (hl i)]
  have stop : (∑ i, m i) * u ≤ charge m q u := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_max_right ..) (hm i)
  linarith only [mesh hm hf hla hk, mesh hm hg hau hk, start, stop]

end OAI.NumberTheory.Langlands.Search.Packing
