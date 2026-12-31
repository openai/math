module

public import OAI.NumberTheory.Langlands.Search.Simplex
public import OAI.NumberTheory.Langlands.Search.Tile.MeshIndex

/-!
# Bump samples and windows

Moments on the full age cube and each initial face. All are averages over the
full cell index type, including the (unused by the bump itself) column coordinate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

variable {g n : ℕ}

def partialBump (s : Finset (Ax g)) (x : Cell g n) : ℝ :=
  max (1 - ∑ a ∈ s, rightEnd (x a).2) 0

def ψ (x : Cell g n) : ℝ := partialBump Finset.univ x

/-- Face obtained by zeroing one age. -/
def face (a : Ax g) (x : Cell g n) : ℝ :=
  partialBump (Finset.univ.erase a) x

/-- Weight read in a given scan window. -/
def weight (s : Win g n) (x : Cell g n) : ℝ :=
  mask (Swath s x) * ψ x

def mean (g n : ℕ) : ℝ := 𝔼 x : Cell g n, ψ x

def second (g n : ℕ) : ℝ := 𝔼 x : Cell g n, ψ x ^ 2

def pilotSecond (g n : ℕ) : ℝ :=
  𝔼 x : Cell g n, mask (Initial (x 0).2) * ψ x ^ 2

lemma partial_nonneg (s) (x : Cell g n) : 0 ≤ partialBump s x := le_max_right ..

lemma partial_le (s) (x : Cell g n) : partialBump s x ≤ 1 :=
  max_le (sub_le_self _ (Finset.sum_nonneg fun _ _ => (rightEnd_pos _).le)) zero_le_one

lemma ψ_nonneg (x : Cell g n) : 0 ≤ ψ x := partial_nonneg ..
lemma ψ_le (x : Cell g n) : ψ x ≤ 1 := partial_le ..
lemma face_nonneg (a) (x : Cell g n) : 0 ≤ face a x := partial_nonneg ..
lemma face_le (a) (x : Cell g n) : face a x ≤ 1 := partial_le ..

lemma weight_nonneg (s) (x : Cell g n) : 0 ≤ weight s x :=
  mul_nonneg (mask_nonneg _) (ψ_nonneg _)

lemma weight_le (s) (x : Cell g n) : weight s x ≤ 1 :=
  (mul_le_of_le_one_left (ψ_nonneg _) (mask_le_one _)).trans (ψ_le _)

/-! ### Dependence on one coordinate -/

lemma ψ_split (x : Cell g n) (a) :
    ψ x = max (face a x - rightEnd (x a).2) 0 := by
  unfold ψ face partialBump
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ← sub_sub, ← max_sub_sub_right]
  rw [max_assoc, max_eq_right (sub_nonpos.mpr (rightEnd_pos _).le)]

lemma ψ_le_face (x : Cell g n) (a) : ψ x ≤ face a x := by
  rw [ψ_split x a]
  exact max_le (sub_le_self _ (rightEnd_pos _).le) (face_nonneg ..)

lemma Initial.le {y : Age g n} (hy : Initial y) : rightEnd y ≤ 1 / B n := by
  rw [← chunk_ratio g n]
  apply div_le_div_of_nonneg_right _ (M_pos' ..).le
  exact_mod_cast (show y.val + 1 ≤ chunk g n from hy)

lemma face_sq_le {x : Cell g n} {a} (h : Initial (x a).2) :
    face a x ^ 2 ≤ ψ x ^ 2 + 2 / B n := by
  have hy := sub_le_iff_le_add.mp (show face a x - rightEnd (x a).2 ≤ ψ x from
    (le_max_left ..).trans_eq (ψ_split x a).symm)
  rw [← sub_le_iff_le_add', sq_sub_sq]
  calc
    _ ≤ (1 + 1) * (1 / B n : ℝ) := mul_le_mul (add_le_add (face_le ..) (ψ_le ..))
      ((sub_le_iff_le_add'.mpr hy).trans h.le) (sub_nonneg.mpr (ψ_le_face ..))
      (by norm_num)
    _ = _ := by ring

open Function

lemma face_update (x : Cell g n) (a) (u) :
    face a (update x a u) = face a x := by
  unfold face partialBump
  congr 2
  exact Finset.sum_congr rfl fun i hi => by
    rw [update_of_ne (Finset.mem_erase.mp hi).1]

lemma ψ_update (x : Cell g n) (a) (u) :
    ψ (update x a u) = max (face a x - rightEnd u.2) 0 := by
  rw [ψ_split _ a, face_update, update_self]

/-! ### Moments -/

lemma avg_square_age (a : Ax g) (f : Age g n → ℝ) :
    (𝔼 u : Square g n a, f u.2) = 𝔼 y, f y := by
  rw [avg_prod]
  simp only [Fintype.expect_const]

lemma bump_moment (s : Finset (Ax g)) {p : ℕ} (hp : 0 < p) :
    let h := 𝔼 x : Cell g n, partialBump s x ^ p
    let c := (p.factorial : ℝ) / (s.card + p).factorial
    h ≤ c ∧ c ≤ h + s.card / M g n := by
  rw [add_comm s.card]
  exact simplex_est (M_pos ..) (fun a (u : Square g n a) => u.2)
    avg_square_age s hp

lemma mean_est (g n : ℕ) :
    mean g n ≤ 1 / (g + 2).factorial ∧
    1 / (g + 2).factorial ≤ mean g n + (g + 1 : ℝ) / M g n := by
  simpa [mean, ψ] using bump_moment (g := g) (n := n) Finset.univ Nat.zero_lt_one

lemma second_est (g n : ℕ) :
    second g n ≤ 2 / (g + 3).factorial ∧
    2 / (g + 3).factorial ≤ second g n + (g + 1 : ℝ) / M g n := by
  simpa [second, ψ] using bump_moment (g := g) (n := n) Finset.univ (by decide : 0 < 2)

lemma face_est (n : ℕ) (a : Ax g) :
    (𝔼 x : Cell g n, face a x ^ 2) ≤ 2 / (g + 2).factorial ∧
    2 / (g + 2).factorial ≤ (𝔼 x : Cell g n, face a x ^ 2) + g / (M g n : ℝ) := by
  simpa [face, Finset.card_erase_of_mem] using
    bump_moment (n := n) (Finset.univ.erase a) (by decide : 0 < 2)

lemma pilotSecond_le (g n : ℕ) : pilotSecond g n ≤ second g n :=
  avg_mono fun _ => mul_le_of_le_one_left (sq_nonneg _) (mask_le_one _)

lemma pilotSecond_lower (g n : ℕ) :
    (1 / (B n : ℝ)) * (2 / (g + 2).factorial - g / (M g n : ℝ) - 2 / B n) ≤
      pilotSecond g n := by
  let a (u : Square g n 0) := mask (Initial u.2)
  have ea : (𝔼 u, a u) = 1 / B n :=
    (avg_square_age _ (fun i => mask (Initial i))).trans (avg_initial ..)
  calc
    _ ≤ (𝔼 u, a u) * (𝔼 x : Cell g n, (face 0 x ^ 2 - 2 / B n)) := by
      rw [ea, Finset.expect_sub_distrib, Fintype.expect_const]
      exact mul_le_mul_of_nonneg_left (sub_le_sub
        (sub_le_iff_le_add.mpr (face_est n (0 : Ax g)).2) le_rfl) (by positivity)
    _ = 𝔼 x : Cell g n, a (x 0) * (face 0 x ^ 2 - 2 / B n) :=
      (avg_factor _ a (fun _ _ => by rw [face_update])).symm
    _ ≤ _ := avg_mono fun _ => mask_mul_le (fun h => sub_le_iff_le_add.mpr (face_sq_le h))

/-! ### Column and scan factors -/

/-- Averaging out the axis-zero column when the rest only depends on its age. -/
lemma avg_col (s : Finset (Col g n 0)) (f : Cell g n → ℝ)
    (proj : Cell g n → Age g n → ℝ)
    (h : ∀ x u, f (update x 0 u) = proj x u.2) :
    (𝔼 x : Cell g n, mask ((x 0).1 ∈ s) * f x) =
      (s.card / (2 * M g n : ℝ)) * 𝔼 x, f x := by
  rw [← avg_update f 0, ← avg_update _ 0, Finset.mul_expect]
  refine avg_congr fun x => ?_
  simp only [avg_prod, update_self, h, Fintype.expect_const]
  rw [show (s.card : ℝ) / (2 * M g n : ℝ) = 𝔼 i, mask (i ∈ s) by
    simpa using (avg_mask s).symm, Finset.expect_mul]
  simp only [Finset.mul_expect]

lemma weight_mean (s : Win g n) : (𝔼 x, weight s x) = mean g n / 2 := by
  unfold weight Swath
  rw [avg_col _ _ (fun x i => max (face 0 x - rightEnd i) 0)
      (fun x u => ψ_update x 0 u), swath_card]
  unfold mean
  have := M_pos' g n
  field_simp

lemma weight_mul (s t : Win g n) (x : Cell g n) :
    weight s x * weight t x =
      mask ((x 0).1 ∈ swathCols s ∩ swathCols t) * ψ x ^ 2 := by
  unfold weight Swath
  rw [Finset.mem_inter, mask_and, sq]
  ring

lemma weight_overlap (s t : Win g n) :
    (𝔼 x, weight s x * weight t x) = overlap g n s t * second g n / 2 := by
  simp only [weight_mul]
  rw [avg_col _ _ (fun x i => max (face 0 x - rightEnd i) 0 ^ 2)
    (fun x u => by rw [ψ_update]), swath_overlap, ← second]
  have := M_pos' g n
  field_simp

lemma pilot_overlap (s t : Win g n) :
    (𝔼 x : Cell g n, weight s x * (mask (Initial (x 0).2) * weight t x)) =
      overlap g n s t * pilotSecond g n / 2 := by
  have e (x : Cell g n) := calc
    weight s x * (mask (Initial (x 0).2) * weight t x) =
      mask (Initial (x 0).2) * (weight s x * weight t x) := mul_left_comm ..
    _ = mask ((x 0).1 ∈ swathCols s ∩ swathCols t) *
          (mask (Initial (x 0).2) * ψ x ^ 2) := by rw [weight_mul, mul_left_comm]
  simp only [e]
  rw [avg_col _ _ (fun x i => mask (Initial i) * max (face 0 x - rightEnd i) 0 ^ 2)
    (fun x u => by rw [update_self, ψ_update]), swath_overlap, ← pilotSecond]
  have := M_pos' g n
  field_simp

end OAI.NumberTheory.Langlands.Search.Tile
