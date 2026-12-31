module

public import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite walks, and sector walk identities

Used for the swap extraction process and the microsegments of the
digit path. Time index `Fin (n+1)`: includes both endpoints, steps
indexed by `Fin n`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

variable {X : Type*} {n : ℕ}

/-- Apply the steps successively. -/
def walk (x : X) (step : Fin n → X → X) : Fin (n+1) → X :=
  Fin.induction x step

@[simp] lemma walk_zero (x : X) (step : Fin n → X → X) :
    walk x step 0 = x := rfl

lemma walk_step (x : X) (step : Fin n → X → X) (i : Fin n) :
    walk x step i.succ = step i (walk x step i.castSucc) := rfl

/-- Induction up to a given time. -/
lemma up_to (p : Fin (n+1) → Prop) (base : p 0) (t : Fin (n+1))
    (step : ∀ i : Fin n, i.castSucc < t → p i.castSucc → p i.succ) : p t := by
  suffices ∀ j, j ≤ t → p j from this t le_rfl
  exact Fin.induction (fun _ => base)
    (fun i ih h => step i h (ih ((Fin.castSucc_le_succ i).trans h)))

lemma walk_map {Y : Type*} (f : X → Y) (x : X) (s : Fin n → X → X) (t : Fin n → Y → Y)
    (h : ∀ i a, f (s i a) = t i (f a)) (j : Fin (n+1)) :
    f (walk x s j) = walk (f x) t j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [walk_step, walk_step, h, ih]

lemma walk_dist [PseudoMetricSpace X] (x y : X) (s : Fin n → X → X)
    (h : ∀ i a b, dist (s i a) (s i b) ≤ dist a b) (j : Fin (n+1)) :
    dist (walk x s j) (walk y s j) ≤ dist x y := by
  induction j using Fin.induction with
  | zero => exact le_rfl
  | succ i ih => rw [walk_step, walk_step]; exact (h i _ _).trans ih

/-- Telescope with a common upper bound. -/
lemma climbs (u : Fin (n+1) → ℝ) (t : Fin (n+1)) (c : ℝ)
    (h : ∀ i : Fin n, u i.succ ≤ u i.castSucc + c) :
    u t ≤ u 0 + t.val * c := by
  induction t using Fin.induction with
  | zero => simp
  | succ i ih =>
    apply (h i).trans
    apply (add_le_add_left ih _).trans_eq
    simp
    ring

/-- Some step witnesses at least the average climb. -/
lemma climb_step [NeZero n] (u : Fin (n+1) → ℝ) :
    ∃ i : Fin n, ∀ t : Fin (n+1),
      u t ≤ u 0 + t.val * (u i.succ - u i.castSucc) := by
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j : Fin n => u j.succ - u j.castSucc)
  exact ⟨i, fun t => climbs u t _ fun j => by linarith [hi j]⟩

/-! ### Sector walks -/

variable [MetricSpace X] [Zero X] [CAT0Cone X]

lemma interp_cone (x y : X) {t : ℝ} (h : 0 ≤ t) (g : t ≤ 1) :
    interp x (coneAdd x y) t = coneAdd x (dilate t y) := by
  simpa [sector] using interp_sector x y zero_le_one (le_refl 0)
    zero_le_one zero_le_one h g

/-- Segment solved exactly when any full step would take the start to y.
f here is any realization of adding a scaled increment. -/
lemma walk_cone [NeZero n] (x y : X) (f : Fin n → X → X)
    (h : ∀ i, ∃ u, coneAdd x u = y ∧ ∀ z, f i z = coneAdd z (dilate n⁻¹ u))
    (t : Fin (n+1)) :
    walk x f t = interp x y ((t.val:ℝ) / n) := by
  have hp (i : Fin (n+1)) : 0 ≤ (i.val:ℝ) / n := by positivity
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hl (i : Fin (n+1)) : (i.val:ℝ) / n ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fin.is_le i
  induction t using Fin.induction with
  | zero => simp
  | succ i ih =>
    obtain ⟨u, rfl, hu⟩ := h i
    rw [walk_step, ih, hu, interp_cone _ _ (hp _) (hl _), interp_cone _ _ (hp _) (hl _),
      coneAdd_flow _ _ (hp _) (by positivity)]
    simp [add_div]

lemma walk_last_cone [NeZero n] (x y : X) (f : Fin n → X → X)
    (h : ∀ i, ∃ u, coneAdd x u = y ∧ ∀ z, f i z = coneAdd z (dilate n⁻¹ u)) :
    walk x f (Fin.last n) = y := by
  rw [walk_cone _ y _ h, Fin.val_last, div_self (NeZero.ne (n:ℝ))]
  simp

lemma walk_norm_cone [NeZero n] (x y : X) (f : Fin n → X → X)
    (h : ∀ i, ∃ u, coneAdd x u = y ∧ ∀ z, f i z = coneAdd z (dilate n⁻¹ u))
    {c : ℝ} (hx : dist x 0 ≤ c) (hy : dist y 0 ≤ c)
    (t : Fin (n+1)) : dist (walk x f t) 0 ≤ c := by
  have hp : 0 ≤ (t.val:ℝ) / n := by positivity
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hl : (t.val:ℝ) / n ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast t.is_le
  rw [walk_cone _ y _ h]
  exact (dist_interp_le _ _ _ hp hl).trans
    ((add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hl))
      (mul_le_mul_of_nonneg_left hy hp)).trans_eq (by ring))

private lemma dist_sq_cmp (a b u v : X) :
    dist (coneAdd a u) (coneAdd b v)^2 ≤ dist a b ^ 2 +
      (2 * (pairing a u - pairing a v + pairing b v - pairing b u) +
      dist u v ^ 2) := by
  have h := pairing_coneAdd_ge a u (coneAdd b v)
  rw [pairing_comm a, pairing_comm u] at h
  rw [dist_sq_eq, dist_sq_eq a b, dist_sq_eq u v]
  simp only [← pairing_self, pairing_coneAdd_self]
  linarith only [h, pairing_coneAdd_ge b v a, pairing_coneAdd_ge b v u,
    pairing_comm a b, pairing_comm a v, pairing_comm u v]

/-- Comparison step in squared distance cost. -/
lemma dist_cmp (a b u v : X) (t : ℝ) (ht : 0 ≤ t) :
    dist (coneAdd a (dilate t u)) (coneAdd b (dilate t v))^2 ≤ dist a b ^ 2 +
      t * (2 * (pairing a u - pairing a v + pairing b v - pairing b u) +
      t * dist u v ^ 2) := by
  apply (dist_sq_cmp ..).trans_eq
  simp only [pairing_dilate_right _ _ ht, dist_dilate _ _ ht]
  ring

/-- Worst separation witnessed by a single worst growth step. -/
lemma worst_cmp [NeZero n] (a b : Fin (n+1) → X) (h0 : a 0 = b 0)
    (u v : Fin n → X)
    (ha : ∀ i, a i.succ = coneAdd (a i.castSucc) (dilate n⁻¹ (u i)))
    (hb : ∀ i, b i.succ = coneAdd (b i.castSucc) (dilate n⁻¹ (v i))) :
    ∃ i : Fin n, ∀ j,
      dist (a j) (b j) ^ 2 ≤
        2 * (pairing (a i.castSucc) (u i) - pairing (a i.castSucc) (v i) +
              pairing (b i.castSucc) (v i) - pairing (b i.castSucc) (u i)) +
        dist (u i) (v i)^2 / n := by
  let d j := dist (a j) (b j) ^ 2
  obtain ⟨i, hi⟩ := climb_step d
  simp only [show d 0 = 0 by simp [d, h0], zero_add] at hi
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hnonneg : 0 ≤ d i.succ - d i.castSucc :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hi (Fin.last n))) hn
  refine ⟨i, fun j => (hi j).trans ?_⟩
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.is_le) hnonneg).trans
  unfold d
  rw [ha, hb, ←le_inv_mul_iff₀ hn, div_eq_mul_inv, mul_comm (_^2), sub_le_iff_le_add']
  exact dist_cmp _ _ _ _ _ (by positivity)

/-- Swap losses on a walk of reflection midpoints. -/
lemma reflection_losses (a : Fin (n+1) → X) (b : Fin n → X) (target : X)
    (hb : ∀ i, dist (b i) target = dist (a i.castSucc) target)
    (ha : ∀ i, a i.succ = dilate (1/2) (coneAdd (a i.castSucc) (b i))) :
    ∑ i : Fin n, dist (a i.castSucc) (b i)^2 ≤ 4 * dist (a 0) target ^ 2 := by
  let q i := 4 * dist (a i) target ^ 2
  calc
    _ ≤ ∑ i : Fin n, (q i.castSucc - q i.succ) := by
      apply Finset.sum_le_sum
      intro i _
      have hp : (0:ℝ) ≤ 1/2 := by norm_num
      have h := dist_interp_sq_le (a i.castSucc) (b i) target hp (by norm_num)
      rw [interp_eq_sector _ _ hp (by norm_num), hb, show (1:ℝ)-1/2=1/2 by norm_num] at h
      unfold q
      rw [ha, dilate_coneAdd _ _ hp]
      unfold sector at h
      linarith only [h]
    _ ≤ q 0 := by
      rw [Finset.sum_sub_distrib]
      have hn : 0 ≤ q (Fin.last _) := mul_nonneg (by norm_num) (sq_nonneg _)
      linarith only [hn, Fin.sum_univ_succ q, Fin.sum_univ_castSucc q]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
