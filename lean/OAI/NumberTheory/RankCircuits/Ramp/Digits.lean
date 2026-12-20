/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Ramp.Clock
public import OAI.NumberTheory.RankCircuits.Igneous.Job
public import OAI.NumberTheory.RankCircuits.NSA.Opack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous

variable (E : EC.Env)

/-- Information for a two-coordinate radix layer. -/
@[internal, trop_unfold] def bitMass : ℝˢ := 2 * primeLog E

@[internal] def bitDepth (j : ℕˢ) : ℝˢ :=
  (j+1 : ℝˢ) * bitMass E

@[internal] def length (p : ℝˢ) : ℕˢ := hnfloor (p / bitMass E)

theorem bitMass_pos : 0 < bitMass E := by trop

theorem length_mono {p q : ℝˢ} (h : p ≤ q) : length E p ≤ length E q := by
  unfold length; cash [bitMass_pos E]

theorem length_spec {p : ℝˢ} (h : 0 ≤ p) :
    length E p * bitMass E ≤ p ∧ p < (length E p + 1 : ℝˢ) * bitMass E := by
  unfold length; constructor <;> cash [bitMass_pos E]

theorem lt_length (j : ℕˢ) (p : ℝˢ) :
    j < length E p ↔ bitDepth E j ≤ p := by
  unfold bitDepth length
  constructor <;> intro h <;> cash [bitMass_pos E]

theorem length_le {n : ℕˢ} {p : ℝˢ} (h : p ≤ n * bitMass E) : length E p ≤ n := by
  unfold length; cash [bitMass_pos E]

@[internal] def theta (p : ℝˢ) (j : ℕˢ) : ℝˢ :=
  temp (p - bitDepth E j)

/-- Amount lacking to full temperature. -/
@[internal] def due (p : ℝˢ) (j : ℕˢ) : ℝˢ :=
  gain - theta E p j

@[trop_trigger theta] theorem theta_bounds (p : ℝˢ) (j : ℕˢ) :
    0 ≤ theta E p j ∧ theta E p j ≤ gain :=
  temp_bounds _

theorem theta_eq (p : ℝˢ) (j : ℕˢ) :
    theta E p j = gain *
      ★[t:=tree, k:=opack (fun i => length E (p - stamp i))](
        t.avg (fun i => if j < k i then 1 else 0)) := by
  have h (i : ℕˢ) : j < length E (p - stamp i) ↔ stamp i ≤ p - bitDepth E j := by
    rw [lt_length]; constructor <;> intro <;> cash
  rw [theta,temp_eq]
  standardize with h
  simp_rw [h]

@[trop_trigger due] theorem due_spec (p : ℝˢ) (j : ℕˢ) :
    due E p j = gain - theta E p j := rfl

theorem due_bounds (p : ℝˢ) (j : ℕˢ) :
    0 ≤ due E p j ∧ due E p j ≤ gain := by trop

theorem theta_mono {p q : ℝˢ} (h : p ≤ q) (j : ℕˢ) :
    theta E p j ≤ theta E q j :=
  temp_mono (by cash)

theorem due_mono {p q : ℝˢ} (h : p ≤ q) (j : ℕˢ) :
    due E q j ≤ due E p j := by trop [theta_mono E h j]

theorem theta_dark {p : ℝˢ} {j : ℕˢ} (h : p < bitDepth E j) :
    theta E p j = 0 :=
  temp_zero (by cash)

theorem theta_bright {p : ℝˢ} {j : ℕˢ}
    (h : bitDepth E j ≤ p - (W + cutoff)) :
    theta E p j = gain :=
  temp_full (by cash)

theorem due_dark {p : ℝˢ} {j : ℕˢ} (h : p < bitDepth E j) :
    due E p j = gain := by rw [due, theta_dark E h, sub_zero]

theorem due_bright {p : ℝˢ} {j : ℕˢ}
    (h : bitDepth E j ≤ p - (W + cutoff)) :
    due E p j = 0 := by rw [due, theta_bright E h, sub_self]

@[internal] def digits (n : ℕˢ) (f : ℕˢ → ℝˢ) : ℝˢ :=
  ★[m:=bitMass E, v:=opack f](∑ j ∈ Finset.range n, v j * m)

private theorem slice (n a b : ℕ) (m u : ℝ) (f : ℕ → ℝ)
    (m0 : 0 ≤ m) (ab : a ≤ b) (bn : b ≤ n)
    (mid : ∀ j, a ≤ j → j < b → f j ≤ u)
    (out : ∀ j, j < n → j < a ∨ b ≤ j → f j ≤ 0) :
    ∑ j ∈ Finset.range n, f j * m ≤ (b - (a:ℝ)) * m * u := by
  let s := Finset.Ico a b
  have sub : s ⊆ Finset.range n := fun _ h =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le bn)
  calc
    _ ≤ ∑ j ∈ s, f j * m := by
      rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum_of_subset_of_nonneg sub (fun j hj h => ?_)
      rw [Finset.mem_range] at hj
      unfold s at h; rw [Finset.mem_Ico] at h
      apply neg_nonneg.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (out _ hj (by omega)) m0
    _ ≤ ∑ _j ∈ s, u * m := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right
        (mid _ (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2) m0
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub ab]; ring

private theorem slice' {n a b : ℕˢ} {u : ℝˢ} {f : ℕˢ → ℝˢ}
    (leg : ∀ i, f i = opack f i) (ab : a ≤ b) (bn : b ≤ n)
    (mid : ∀ j, a ≤ j → j < b → f j ≤ u)
    (out : ∀ j, j < n → j < a ∨ b ≤ j → f j ≤ 0) :
    digits E n f ≤ (b - (a:ℝˢ)) * bitMass E * u := by
  obtain ⟨f,rfl⟩ : IsInternal f := ⟨_,funext leg⟩
  have m0 := (bitMass_pos E).le
  standardize with m0 ab bn mid out
  exact slice _ _ _ _ _ _ m0 ab bn mid out

theorem digits_upper {n : ℕˢ} {f : ℕˢ → ℝˢ} {a b u : ℝˢ}
    (leg : ∀ i, f i = opack f i) (a0 : 0 ≤ a) (ab : a ≤ b) (bn : b ≤ n * bitMass E)
    (p : 0 ≤ u)
    (mid : ∀ j, a < bitDepth E j → bitDepth E j ≤ b → f j ≤ u)
    (out : ∀ j, j < n → bitDepth E j ≤ a ∨ b < bitDepth E j → f j ≤ 0) :
    digits E n f ≤ (b-a+bitMass E)*u := by
  refine (slice' E (u:=u) leg (length_mono E ab) (length_le E bn) ?_ ?_).trans ?_
  · intro j lo hi
    exact mid j (by rwa [← not_le, ← lt_length, not_lt]) ((lt_length ..).mp hi)
  · intro j jn jb
    apply out j jn
    rwa [← not_le, ← lt_length, ← lt_length, not_lt]

  · apply mul_le_mul_of_nonneg_right _ p
    cash [length_spec E a0, length_spec E (a0.trans ab)]

theorem digits_lower {n : ℕˢ} {f : ℕˢ → ℝˢ} {a b u : ℝˢ}
    (leg : ∀ i, f i = opack f i) (a0 : 0 ≤ a) (ab : a ≤ b) (bn : b ≤ n * bitMass E)
    (p : 0 ≤ u)
    (mid : ∀ j, a < bitDepth E j → bitDepth E j ≤ b → u ≤ f j)
    (nn : ∀ j, 0 ≤ f j) :
    (b-a-bitMass E)*u ≤ digits E n f := by
  obtain ⟨f,rfl⟩ : IsInternal f := ⟨_,funext leg⟩
  have eq : digits E n (fun j => -f j) = - digits E n f := by
    standardize; simp [Finset.sum_neg_distrib]
  rw [← neg_le_neg_iff, ← eq, ← mul_neg]
  refine (slice' E (u:= -u) (by intro; standardize; rfl) (length_mono E ab) (length_le E bn) ?_ ?_).trans ?_
  · intro j lo hi
    exact neg_le_neg (mid j (by rwa [← not_le, ← lt_length, not_lt]) ((lt_length ..).mp hi))
  · exact fun j _ _ => neg_nonpos.mpr (nn j)

  · apply mul_le_mul_of_nonpos_right _ (neg_nonpos.mpr p)
    cash [length_spec E a0, length_spec E (a0.trans ab)]

end OAI.NumberTheory.RankCircuits.Ramp
