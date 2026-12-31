module

public import OAI.NumberTheory.Langlands.Search.Check

/-!
# Paying a check with place bonuses

In applications the height submodularity savings can be summed over places.
This file abstracts over the local input on a single place and a single window.
See also `Bridge` for the prism connection.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Search

variable {ι S : Type} [CompleteLattice S]

def WithBonus (h : S → EReal) (n : ι → ℝ) (bonus : ι → ℝ → ℝ → S → S → ℝ) : Prop :=
  ∀ u v (s : Finset ι) (a b : ι → ℝ),
    h (u ⊓ v) + h (u ⊔ v) +
      ↑(∑ i ∈ s, n i * bonus i (a i) (b i) u v : ℝ) ≤ h u + h v

variable {h : S → EReal} {n : ι → ℝ} {bonus : ι → ℝ → ℝ → S → S → ℝ}

lemma WithBonus.budget (hb : WithBonus h n bonus) (hn : ∀ u, 0 ≤ h u) (h0 : h ⊥ = 0) :
    IsBudget h := by
  refine ⟨hn, h0, fun u v => ?_⟩
  simpa using hb u v ∅ 0 0

/-- Convert from a supermodular degree convention. -/
lemma WithBonus.of_neg {d : S → EReal} (hd : ∀ u, d u ≠ ⊤)
    (ha : ∀ u v (s : Finset ι) (a b : ι → ℝ),
      d u + d v + ↑(∑ i ∈ s, n i * bonus i (a i) (b i) u v : ℝ) ≤
        d (u ⊔ v) + d (u ⊓ v)) :
    WithBonus (fun u => -d u) n bonus := by
  intro u v s a b
  let r := ∑ i ∈ s, n i * bonus i (a i) (b i) u v
  have hn (x y) : -(d x + d y) = -d x + -d y :=
    EReal.neg_add (.inr (hd y)) (.inl (hd x))
  change -d _ + -d _ + (r:EReal) ≤ _
  rw [← hn, ← hn, add_comm (d (u ⊓ v))]
  refine le_trans (add_le_add (EReal.neg_le_neg_iff.mpr (ha u v s a b)) le_rfl) ?_
  change -(d u + d v + (r:EReal)) + r ≤ _
  rw [EReal.neg_add (.inr (by simp)) (.inr (by simp))]
  change -(d u + d v) + -↑r + ↑r ≤ _
  rw [add_assoc, ← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]

lemma WithBonus.attach (hb : WithBonus h n bonus)
    (u v : S) (s : Finset ι) (a b : s → ℝ) :
    h (u ⊓ v) + h (u ⊔ v) +
      ↑(∑ i : s, n i * bonus i (a i) (b i) u v : ℝ) ≤ h u + h v := by
  classical
  let ext (f : s → ℝ) (i : ι) := if hi : i ∈ s then f ⟨i,hi⟩ else 0
  have he (f : s → ℝ) (i : s) : ext f i = f i := by simp [ext]
  have ha := hb u v s (ext a) (ext b)
  rw [← Finset.sum_attach] at ha
  simpa only [he, Finset.attach_eq_univ] using ha

variable [Ranked S]

def PaidBy (bonus : ℝ → ℝ → S → S → ℝ) (α err : ℝ) (F G : Score S) : Prop :=
  ∀ u v a b, a ≤ b →
    α * (charge u v F G a b - err) ≤ bonus (α*a) (α*b) u v

variable {L : Type} [CompleteLattice L]
  {H : Score L → Score S} {total err : ℝ} {pred : Score L → Score L → Prop}

lemma WithBonus.canPay (hb : WithBonus h n bonus)
    (s : Finset ι) (α : s → ℝ) (f g : s → Score L)
    (hn : ∀ i : s, 0 ≤ n i) (ha : ∀ i, 0 ≤ α i)
    (ht : total ≤ ∑ i : s, n i * α i)
    (hp : ∀ i, pred (f i) (g i))
    (paid : ∀ i : s, PaidBy (bonus i) (α i) err (H (f i)) (H (g i))) :
    canPay H h total err pred := by
  refine ⟨s, inferInstance, fun i => n i * α i, f, g, fun i => mul_nonneg (hn i) (ha i), ht, hp, ?_⟩
  intro u v a b hab
  refine le_trans ?_ (hb.attach u v s (fun i => α i*a) (fun i => α i*b))
  refine add_le_add le_rfl (EReal.coe_le_coe (Finset.sum_le_sum ?_))
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (paid i u v a b hab) (hn i)

end OAI.NumberTheory.Langlands.Search
