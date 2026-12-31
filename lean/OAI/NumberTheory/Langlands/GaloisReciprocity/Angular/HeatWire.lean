module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Tail
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Volumes
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Armed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian

/-!
# More heat tag lemmas
Tail control on static embedded flags, tag norms, and wiring for
square-grid readings in Angular.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Real _root_.MeasureTheory ProbabilityTheory

variable {S : Static} {C : Climate S} {A B D : Alphabet}

private lemma clip_small : (∫ x : ℝ, x^4 ∂gaussianReal 0 1) ≤ 4^4 := by
  let μ := gaussianReal 0 1
  calc
    _ ≤ ∫ x, 24 * (exp (1*x) + exp (-1*x)) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun x ↦ by dsimp; positivity)
        (((integrable_exp_mul_gaussianReal _).add
          (integrable_exp_mul_gaussianReal _)).const_mul _) (.of_forall fun x ↦ ?_)
      dsimp
      simp only [one_mul, neg_mul]
      have h := pow_div_factorial_le_exp _ (abs_nonneg x) 4
      rw [show |x|^4 = x^4 from (even_two_mul 2).pow_abs x] at h
      norm_num [Nat.factorial] at h
      rcases abs_cases x with hx|hx <;> rw [hx.1] at h <;> linarith [exp_pos x, exp_pos (-x)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (integrable_exp_mul_gaussianReal _)
        (integrable_exp_mul_gaussianReal _)]
      change 24 * (mgf id μ 1 + mgf id μ (-1)) ≤ _
      dsimp only [μ]
      rw [mgf_id_gaussianReal]
      norm_num
      have h := add_one_le_exp (-(1/2))
      rw [exp_neg] at h
      field_simp at h
      linarith

lemma tail_embed (h : C.Valid) (x : EN.State C.G A) :
    Tail (C.embed x) (4 * dist (C.embed x) 0) := by
  let r := dist (C.embed x) 0
  have hr : 0 ≤ r := dist_nonneg
  have law := h.law_embed x
  rw [← h.pairing_embed, pairing_self] at law
  have g : (gaussianReal 0 1).map (fun t ↦ r * t) = gaussianReal 0 (r^2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    rw [coe_toNNReal _ (sq_nonneg _)]
    rfl
  change Tail _ (4 * r)
  refine Tail.of_fourth (show r ≤ 4 * r by linarith) (fun t ↦ t^4) ?_ (.of_forall fun _ ↦ le_rfl) ?_
  · rw [law]
    simpa [Real.norm_eq_abs,(by decide : Even (4:ℕ)).pow_abs] using
      (memLp_id_gaussianReal' _ (by norm_num)).integrable_norm_pow' (p := 4)
  · rw [law, ← g, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [mul_pow, integral_const_mul]
    rw [mul_comm]
    gcongr
    exact clip_small

variable (h : C.Valid)
include h

lemma size_tag (p : Port A B) (t : ℝ) :
    dist (C.tag p t) 0 = |t| * √(bulk A) := by
  simpa [h.tag_zero, bulk] using h.dist_tag p t 0

lemma tail_tag (p : Port A B) (t : ℝ) : Tail (C.tag p t) (4 * (|t| * √(bulk A))) := by
  rw [← size_tag h p t, h.tag_eq]
  exact tail_embed h _

lemma tail_thermal (A : Alphabet) (t : ℝ) : Tail (C.thermal A t) (4 * (|t| * √(bulk A))) := by
  rw [← C.tag_refl]
  exact tail_tag h _ _

lemma tag_via_orbit (p : Port A B) (q : Port D B)
    (hp : ∀ x y, q.Orbit x y ↔ p.get x = p.get y)
    {t : ℝ} (ht : 0 ≤ t) :
    C.tag p t = C.thermal B t + C.tag q (-t) := by
  calc
    _ = C.tag q.piece.compl.port t := h.tag_eq_hot ht fun x y ↦ by
      rw [← hp, Port.orbit_iff_compl]
      rfl
    _ = _ := by
      rw [h.tag_via_compl]
      congr 2
      exact q.piece_port

omit h
namespace Square

open Tiles Tiles.Stage
variable {r n : ℕ} [NeZero n]

def shrink : Port ((torus 1 n).prod (torus r n)) (both r n) where
  get x := (fun _ ↦ x.1, x.2)
  put _ a := (a.1 0, a.2)
  get_put _ a := Prod.ext (funext fun _ ↦ congrArg a.1 (Subsingleton.elim _ _)) rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

private lemma row_eq (a : Fin r → ℝ) (y : Fin r → ZMod n) :
    Tiles.row n a (atPoint y) 1 0 = along a y := by
  simp only [Tiles.row, along, atPoint, mul_one, add_zero, dotProduct, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  have : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

include h in
lemma tag_row (a : Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    C.tag (row n a) t = S.run shrink (C.tag (bare n n a (fun _ : Fin 1 ↦ 1)) t) := by
  rw [← C.tag_trans]
  apply h.tag_eq_hot ht
  intro x y
  simp only [Port.get_trans, shrink, row, bare, row_eq]
  exact ⟨fun e ↦ funext fun _ ↦ e, fun e ↦ congrFun e 0⟩

def mirror : Port (both r n) (both r n) where
  get x := (x.1, -(x.2 : Fin r → ZMod n))
  put _ x := (x.1, -(x.2 : Fin r → ZMod n))
  get_put := by simp
  put_get := by simp
  put_put _ _ _ := rfl

private lemma col_eq (a : Fin r → ℝ) (z : ZMod n) :
    Tiles.col n a (fraction n z) = across a z := by
  funext j
  simp only [Tiles.col, across, fraction]
  congr 2
  have : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

include h in
lemma tag_col (a : Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    C.tag (col n a) t =
      C.thermal _ t + S.run mirror (C.tag (hide (letter n) n a (fraction n)) (-t)) := by
  rw [← C.tag_trans]
  refine tag_via_orbit h _ _ ?_ ht
  rintro ⟨z,x⟩ ⟨w,y⟩
  simp only [Port.Orbit, Port.put_trans, Port.get_trans, col, hide, mirror, col_eq]
  rw [Prod.mk.injEq, and_iff_right rfl]
  rw [show -(-(x : Fin r → ZMod n) - across a z + across a w) =
    x + across a z - across a w by abel]
  exact sub_eq_iff_eq_add

lemma bulk_both : bulk (both r n) = (1+r) * log n := by
  rw [bulk_lab, show bulk (circle n) = log n from bulk_zmod n,
    show bulk (torus r n) = r * log n from bulk_z n r, add_mul, one_mul]

end Square

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
