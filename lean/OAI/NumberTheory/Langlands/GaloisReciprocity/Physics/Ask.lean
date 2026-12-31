module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.PriceAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.PivotTag
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-! Pricing on a scene: decomposition and norm bounds. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Pitch Fwd

variable {S : Static} {A B : Alphabet} {κ : Type} [Fintype κ]

lemma cost_eq (T : Stage S κ A) (h : T.Sound) (D : S.Flag B)
    (G : κ → S.Flag (A.prod B)) (w : ℝ) :
    T.cost D G + T.rank * w = ∑ i, T.wt i * (
      -((T.pane i).adjoin ((T.res i).flag T.point) D).pair ((T.pane i).play (G i))
        + (T.pane i).rank * w) := by
  rw [Stage.cost, h.pair_eq, h.rank_eq, ← Finset.sum_neg_distrib, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.res_draw, Stage.base, Beam.flag_adjoin]
  ring

variable {W : Type} [Finite W] [CommRing W] {υ ι : Type} [Fintype υ] [Fintype ι]
variable (C : Climate S) (p : Port (GroupLab W υ) A) (b : Ori)

lemma ask_eq (T : Stage S κ A) (h : T.Sound) (x r) :
    ask C p b T x r = ∑ i, T.wt i *
      price C p b (T.pane i) ((T.res i).flag T.point) x (r i) :=
  cost_eq T h _ (pivot C p b ∘ r) _

lemma stackAsk_eq (T : Stage S κ A) (h : T.Sound) (x) (r : κ → ι → υ → W) :
    stackAsk C p b T x r = ∑ i, T.wt i *
      stackPrice C p b (T.pane i) ((T.res i).flag T.point) x (r i) :=
  cost_eq T h _ (stack C p b ∘ r) _

section Scene

variable {C}
variable [Nontrivial W]

lemma pivot_norm (h : C.Valid) (r) : dist (pivot C p b r) 0 = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [← pairing_self, h.pairing_pivot, one_pow]

lemma draw_pivot_norm (h : C.Valid) {X : Scene S κ} (u : X.Sound) (r) :
    dist (X.draw (pivot C p b ∘ r)) 0 = X.rank := by
  apply (sq_eq_sq₀ dist_nonneg X.rank_nonneg).mp
  have t : X.rank ^ 2 = X.rank := by rcases X.rank_spec with g|g <;> rw [g] <;> norm_num
  rw [← pairing_self, Score2.pairing_eq, u.pair_draw, t, u.rank_eq]
  simp only [Function.comp_apply, ← Score2.pairing_eq, h.pairing_pivot, mul_one]

theorem ask_nonneg [PriceAPI] (h : C.Valid) (T : Stage S κ A) (u : T.Sound) (x r) :
    0 ≤ ask C p b T x r := by
  rw [ask_eq C p b T u]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (u.nonneg i) ((PriceAPI.get h p _).nonneg ..)

theorem stackAsk_nonneg [PriceAPI] (h : C.Valid) (T : Stage S κ A) (u : T.Sound)
    (x) (r : κ → ι → υ → W) :
    0 ≤ stackAsk C p b T x r := by
  rw [stackAsk_eq C p b T u]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (u.nonneg i) ((PriceAPI.get h p _).stack_nonneg ..)

omit [CommRing W] in
lemma tag_wire_norm (h : C.Valid) (p : Port (WordLab W) A) (t : ℝ) :
    dist (C.tag p (t * temp W)) 0 = |t| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [← pairing_self, h.pairing_tag, ← sq, mul_pow, mul_assoc, sq_abs]
  change _ * (_ * Real.log (Nat.card W)) = _
  rw [temp_sq_mul, mul_one]

omit [CommRing W] in
lemma tag_pole_norm (h : C.Valid) (p : Port (WordLab W) A) :
    dist (C.tag p (pole W b)) 0 = 1 := by
  cases b
  · simpa [pole] using tag_wire_norm h p 1
  · simpa [pole] using tag_wire_norm h p (-1)

lemma tag_group_norm (h : C.Valid) (t : ℝ) :
    dist (C.tag p (t * temp W)) 0 = |t| * √(Fintype.card υ) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [← pairing_self, h.pairing_tag, ← sq, mul_pow, mul_assoc]
  change _ * (_ * Real.log (Nat.card (υ → W))) = _
  rw [temp_sq_mul_card_fun, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]

omit [CommRing W] in
lemma abs_plain_sub_le (h : C.Valid) (x x' : EN.State C.G (WordLab W)) :
    |plain W C b x - plain W C b x'| ≤ dist (gas W C x) (gas W C x') := by
  rw [plain, plain, ← Score2.pairing_eq, ← Score2.pairing_eq]
  refine (abs_pairing_sub_le ..).trans ?_
  rw [← Climate.tag_refl, tag_pole_norm b h, mul_one]

/-- Variation in both stage point and adjoined fresh state. -/
lemma abs_ask_sub_le (h : C.Valid) {X : Scene S κ} (u : X.Sound)
    (y y' : X.Flag A) (x x' r) :
    |ask C p b ⟨X,y⟩ x r - ask C p b ⟨X,y'⟩ x' r| ≤
      dist y y' + 2 * dist (gas W C x) (gas W C x') := by
  rw [ask, ask, Stage.cost, Stage.cost, add_sub_add_comm]
  refine (abs_add_le ..).trans ?_
  rw [two_mul, ← add_assoc]
  apply add_le_add
  · rw [neg_sub_neg, abs_sub_comm, ← Score2.pairing_eq, ← Score2.pairing_eq]
    refine (abs_pairing_sub_le ..).trans ?_
    change _ * dist (X.draw _) _ ≤ _
    rw [draw_pivot_norm p b h u]
    apply le_trans (mul_le_of_le_one_right dist_nonneg X.rank_le_one)
    refine (dist_triangle _ (X.adjoin y' (gas W C x)) _).trans ?_
    change dist (X.adjoin y _) _ + dist _ (X.adjoin y' _) ≤ _
    rw [Screen.dist_adjoin_left, Screen.dist_adjoin_right]
    exact add_le_add le_rfl (mul_le_of_le_one_left dist_nonneg X.rank_le_one)
  · change |X.rank * _ - X.rank * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg X.rank_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) X.rank_le_one).trans (abs_plain_sub_le b h x x')

end Scene

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
