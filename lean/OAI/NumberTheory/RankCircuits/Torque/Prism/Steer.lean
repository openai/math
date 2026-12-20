module

public import OAI.NumberTheory.RankCircuits.Torque.Prism.Spoke
public import OAI.NumberTheory.RankCircuits.Torque.Sticky.Rank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Pas Sticky

def bin : Bool → Bin
  | false => .main
  | true => .store

/-- Steering: chunk order for batches with the given direction,
at jitter sign σ. -/
def steer (D : Dir) (σ : ℝ) : Route where
  first := decide (D.d = 1)
  rev b := decide (D.m (bin b)*σ ≠ 1)

lemma high (D : Dir) (σ b) :
    D.b (bin b) = if b = (steer D σ).first then -1 else 1 := by
  rcases D.sign with h|h <;> cases b <;> norm_num [bin, steer, h, Dir.b]

lemma slopeSign (D : Dir) {σ} (h : IsSign σ) (b) :
    D.m (bin b)*σ = if (steer D σ).rev b then -1 else 1 := by
  rcases D.slope (bin b) with e|e <;> rcases h with rfl|rfl <;> norm_num [steer, e]

lemma spun {m r} (t : Teeth m r) (D : Dir) {σ} (h : IsSign σ) (b i) :
    jitter r (orient ((steer D σ).rev b) (i : Fin m)) = D.m (bin b) * σ * jitter r i := by
  rw [slopeSign D h]
  cases (steer D σ).rev b
  · simp [orient]
  · simpa [orient] using t.jitter_rev i


lemma spoke_steer {m r} (t : Teeth m r) (D : Dir) {σ} (h : IsSign σ) (b i) :
    2 * spoke (m := m) r 1 ((steer D σ).pos (b,i)) =
      -D.b (bin b) - D.m (bin b) * (σ * jitter r i) := by
  rw [← mul_assoc, ← spun t D h, high D σ]
  split
  next e =>
    rw [show (steer D σ).pos (b,i) = fstRow (orient ((steer D σ).rev b) i) from ?_,
      t.spoke_fst, neg_neg]
    exact Fin.ext (by rw [Route.pos_apply, ite_eq_left e, val_fstRow, zero_add])
  next e =>
    rw [show (steer D σ).pos (b,i) = sndRow (orient ((steer D σ).rev b) i) from ?_,
      t.spoke_snd]
    exact Fin.ext (by rw [Route.pos_apply, ite_eq_right e, val_sndRow])

lemma range_order {A : Card} {D} (h : A.Sorted D 0) {i j}
    (p : D.b i = -1) (q : D.b j = 1) {u v} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    A.b i + A.m i*u ≤ A.b j + A.m j*v := by
  have a : A.m i*u ≤ |A.m i| := by
    apply (le_abs_self _).trans; rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hu
  have b : -(A.m j*v) ≤ |A.m j| := by
    apply (neg_le_abs _).trans; rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hv
  have g := h.gap
  rcases D.sign with e|e <;> cases i <;> cases j <;>
    simp [Dir.b, e] at p q g <;> linarith


namespace Rail

variable {S : Type*} {m : ℕ} (R : Rail S m) {r : ℕ} {σ : S → ℝ}

def wind (r : ℕ) (σ : S → ℝ) (s : S) := σ s * jitter r (R.page.get s)

def stripe (r : ℕ) (σ : S → ℝ) (A : Card) (s : S) :=
  A.b (bin (R.bit.get s)) + A.m (bin (R.bit.get s)) * R.wind r σ s

lemma wind_abs (p : ∀ s, IsSign (σ s)) (h : Teeth m r) (s) : |R.wind r σ s| ≤ 1 := by
  rw [wind, abs_mul, (p s).abs, one_mul]
  exact h.jitter_abs _

lemma spoke_wind (p : ∀ s, IsSign (σ s)) (h : Teeth m r) (D s) :
    2 * spoke r 1 (R.pos (fun u => steer D (σ u)) s) =
      -D.b (bin (R.bit.get s)) - D.m (bin (R.bit.get s)) * R.wind r σ s :=
  spoke_steer h D (p s) ..

lemma stripe_rank (p : ∀ s, IsSign (σ s)) (h : Teeth m r) (A : Card) (D w s) :
    R.stripe r σ (A.rank D w) s = R.stripe r σ A s +
      2*w*spoke r 1 (R.pos (fun u => steer D (σ u)) s) := by
  dsimp [stripe, Card.rank]
  linear_combination -w * R.spoke_wind p h D s


lemma stripe_ordered (p : ∀ s, IsSign (σ s)) (h : Teeth m r) {A : Card} {D}
    (d : A.Sorted D 0) :
    R.Ordered (fun s => steer D (σ s)) (R.stripe r σ A) := by
  intro s t _ l
  unfold stripe
  by_cases e : R.bit.get s = R.bit.get t
  · have v := mul_le_mul_of_nonneg_left (spoke_mono r zero_le_one l) (by norm_num : (0:ℝ) ≤ 2)
    rw [R.spoke_wind p h D, R.spoke_wind p h D, e] at v
    rw [e]
    have b := d.slope (bin (R.bit.get t))
    rcases D.slope (bin (R.bit.get t)) with z|z <;> rw [z] at b v <;> nlinarith
  have f : R.bit.get t ≠ (steer D (σ t)).first := by
    intro ht
    have pt := (R.pos_chunk (r := fun u => steer D (σ u)) t).mpr ht
    have hs := (R.pos_chunk (r := fun u => steer D (σ u)) s).mp (lt_of_le_of_lt l pt)
    exact e (hs.trans ht.symm)
  have g : R.bit.get s = (steer D (σ t)).first := by
    revert e f
    cases R.bit.get s <;> cases R.bit.get t <;> cases (steer D (σ t)).first <;> decide
  exact range_order d (by rw [high D (σ t), ite_eq_left g]) (by rw [high D (σ t), ite_eq_right f])
    (R.wind_abs p h s) (R.wind_abs p h t)

end Rail
end OAI.NumberTheory.RankCircuits.Prism
