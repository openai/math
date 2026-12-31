module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shelf
public import OAI.ArithmeticGeometry.Langlands.PairStair
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Sliding the tracks to a stripe

Proof of `FramesRule` and hence `FrameRule` using pairing staircase.
Each side's readings, after adding `front`, are exactly the readings
in the appropriate stripe: co-hyperplanes of (empty → front), and
lines of (front → full). Thus on test pairings, the low family plus
`card * front` is bounded by `(card-1)*front`. On the high side the
same holds when we include the negative full point, `back`, on the left.

Errors from layouts as usual.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open Word Real Panel

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {b n : ℕ} {A η : ℝ} (c : Codec E K) (R : Rows G K)

variable [EvalAPI]

private lemma slide {X : C} (P : Panel (Tape R n) C D)
    (h : Cap R P A) (hb : b ≤ n)
    {ι : Type} [Finite ι] {L : Layout X ι} (fine : L.Fine η)
    {x : ι → BookPoint (Tape R n)} (hx : P.Calm x A)
    (y : ι → Reading (Tape R n))
    (he : ∀ i Y, coneAdd (P.book Y (x i)) (stop c R P Y hb) = P.book Y (y i).point) z :
    pairing (P.eval L x) z + pairing (stop c R P X hb) z ≤
      pairing (P.eval L (fun i => (y i).point)) z + 2 * (evalConst * η * A) * dist z 0 := by
  cases nonempty_fintype ι
  unfold stop at *
  have hy : P.Calm (fun i => (y i).point) A := ⟨h.nonneg, fun _ => h.reading _⟩
  have hs := h.reading (front c R hb)
  have e := (abs_le.mp (P.evalSpec.add_error fine hx (P.calm_const hs) hy)).2
  simp only [he, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, sqrt_zero, sub_zero] at e
  have cost {v w : Score2 (Sb (P.J X))} (d : dist v w ≤ evalConst * η * A) :=
    abs_le.mp ((abs_pairing_sub_le v w z).trans (mul_le_mul_of_nonneg_right d dist_nonneg))
  linear_combination (cost (P.eval_dist_book fine hs)).1 + (cost e).2 +
    pairing_coneAdd_ge (P.eval L x) (P.eval L (fun _ => (front c R hb).point)) z

section

variable {X : C} (P : Panel (Tape R n) C D) (h : Cap R P A) (hb : b ≤ n)
include h

private lemma slide_low {ι : Type} [Finite ι] {L : Layout X ι}
    (fine : L.Fine η) (g : ι → G) z :
    pairing (low c R P hb L g) z + pairing (stop c R P X hb) z ≤
      pairing (P.eval L (fun i =>
        (((Tile.word c hb).preStripe Unit R.ι).along .col (redVec b (R.col (g i)))).point)) z +
      2 * (evalConst * η * A) * dist z 0 := by
  refine slide c R P h hb fine (h.calm_low c hb g) _ (fun i Y => ?_) z
  have e : (Tile.word c hb).top ∘ redVec n (R.col (g i)) = redVec b (R.col (g i)) :=
    funext fun _ => reduce_red (by omega) _
  rw [← e]
  exact (Tile.word c hb).erase_add_pre (P.book Y) ((col_prim R (g i)).map _)

private lemma slide_high {ι : Type} [Finite ι] {L : Layout X ι}
    (fine : L.Fine η) (g : ι → G) z :
    pairing (high c R P hb L g) z + pairing (stop c R P X hb) z ≤
      pairing (P.eval L (fun i =>
        (((Tile.word c hb).sufStripe Unit R.ι).along .line (redVec (n-b) (R.row (g i)))).point)) z +
      2 * (evalConst * η * A) * dist z 0 := by
  refine slide c R P h hb fine (h.calm_high c hb g) _ (fun i Y => ?_) z
  have e : (Tile.word c hb).tail ∘ redVec n (R.row (g i)) = redVec (n-b) (R.row (g i)) :=
    funext fun _ => reduce_red (by omega) _
  rw [← e]
  exact (Tile.word c hb).peek_add_pre (P.book Y) ((row_prim R (g i)).map _)

end

omit [EvalAPI] in
private lemma cancel {Ω : Type} [Finite Ω] [Nonempty Ω]
    {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X)
    (A : Reading Ω) {N : ℝ} (hN : 1 ≤ N) z :
    pairing (B (StairSide.line.total N A ⊤)) z + pairing (B (BookPoint.const (-1))) z ≤
      (N-1) * pairing (B A.point) z := by
  apply (pairing_coneAdd_ge ..).trans
  have h := sub_nonneg.mpr hN
  rw [← pairing_dilate _ _ h, ← Book.map_scale _ _ h, StairSide.total, Reading.point_top]
  obtain ⟨ι, _, p, v, eq⟩ := (A.point.scale (N-1)).exists_page
  have e : v + (fun _ => 1) + (fun _ => -1) = v := by ext; simp
  rw [eq, ← p.point_const 1, ← p.point_const (-1), p.add_point, ← B.map_point_add, e]


omit [EvalAPI] in
private lemma combine {ι : Type} [Fintype ι]
    {r fees loss total back front : ℝ} {x y : ι → ℝ}
    (slide : ∀ i, x i + front ≤ y i + fees)
    (stair : ∑ i, y i ≤ total + loss)
    (total_pair : total + back ≤ (Fintype.card ι - 1 : ℝ) * front)
    (error : loss + Fintype.card ι * fees ≤ r) :
    (∑ i, x i) + back + front ≤ r := by
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => slide i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
  linear_combination s + stair + total_pair + error


omit [EvalAPI] in
private lemma factor (N k : ℝ) (hN : 0 ≤ N) :
    ∃ F, ∀ r η A d : ℝ, 0 ≤ r → 0 ≤ η → 0 ≤ A → 0 ≤ d →
      stairError K N (r * Nat.card Unit * k) (η * A) * d +
        N * (2 * (evalConst * η * A) * d) ≤ F * (√r + η * A) * d := by
  refine ⟨stairError K N k 1 + N * (2 * evalConst), fun r η A d hr he ha hd => ?_⟩
  rw [Nat.card_unique, Nat.cast_one, mul_one]
  have e : stairNoise K N (r * k) = √r * stairNoise K N k := by
    unfold stairNoise
    rw [← sqrt_mul hr, mul_left_comm]
  rw [stairError, stairError, e]
  have hn : 0 ≤ stairNoise K N k := sqrt_nonneg _
  have h := evalConst_pos
  have p : 0 ≤ d * (evalConst * (N+1) * (η*A * stairNoise K N k + N * √r) +
           N * (2 * evalConst) * √r) := by positivity
  linear_combination p


public theorem framesRule [PairStair] (k : ℕ) : ∃ F, FramesRule c R k F := by
  have hN : 1 ≤ (Fintype.card R.ι : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨F, error⟩ := factor (K := K) (Fintype.card R.ι) k (by positivity)
  refine ⟨F, ?_⟩
  intro C D _ _ _ _ _ _ b n hb P X A η h pos ι _ L fine g z
  have fees := error P.rate η A (dist z 0) P.rate_nonneg pos.le h.nonneg dist_nonneg
  constructor
  · rintro ⟨f, hf, close⟩
    have stair := PairStair.const P .col ((Tile.word c hb).preStripe Unit R.ι)
      (fun i j => R.col (g i j)) pos fine (h.reading _) hf (fun i j =>
        by rw [dist_eq_norm_sub]; exact ((R.col_red _).eq_iff (R.col_red _)).mp (close i j).col) z
    rw [Tile.full_preStripe] at stair
    rw [← add_zero (∑ _, _)]
    refine combine (fun i => slide_low c R P h hb ((fine i).of_sq pos) (g i) z)
      stair ?_ fees
    simp only [Tile.preStripe, StairSide.total_col_bot]
    rw [Book.map_scale _ _ (sub_nonneg.mpr hN), add_zero, pairing_dilate _ _ (sub_nonneg.mpr hN)]
    exact le_rfl
  · rintro ⟨f, hf, close⟩
    have stair := PairStair.const P .line ((Tile.word c hb).sufStripe Unit R.ι)
      (fun i j => R.row (g i j)) pos fine (h.reading _) hf
      (fun i j => by rw [dist_eq_norm_sub]; exact Rows.congr_iff.mp (close i j)) z
    rw [Tile.full_sufStripe] at stair
    exact combine (fun i => slide_high c R P h hb ((fine i).of_sq pos) (g i) z)
      stair (cancel (P.book X) (front c R hb) hN z) fees

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
