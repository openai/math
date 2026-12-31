module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Fuzz
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.Noise.Mass
import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-!
# Transmission under small lists

The pairing prediction bound costs twice the entropy of the prediction
error. When this error lives on a list with logarithmic size `o(k)`, the cost
after word-temperature scaling vanishes uniformly.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open ArithmeticGeometry.Langlands SetTheory.Langlands

open _root_.Filter Noise Real EN
open scoped Topology

private lemma list_entropy (k n : ℕ) {A D : Alphabet} (f : A → D)
    (hf : Few (listSize k ^ n) f) :
    (FinLaw.unif A).entropy f ≤ n * (k : ℝ) ^ (0.94 : ℝ) := by
  have hx := hf.ncard_le
  rw [← Nat.card_coe_set_eq] at hx
  let g (x : A) : Set.range f := ⟨_, x, rfl⟩
  calc
    _ ≤ (FinLaw.unif A).entropy g := FinLaw.entropy_comp_le _ g Subtype.val
    _ ≤ log (Nat.card (Set.range f)) := FinLaw.entropy_le_log_card _ _
    _ ≤ log (exp ((k : ℝ) ^ (0.94 : ℝ)) ^ n) := by
      refine log_le_log (by exact_mod_cast Nat.card_pos) ?_
      calc
        _ ≤ (listSize k : ℝ) ^ n := by exact_mod_cast hx
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_pos _).le) n
    _ = _ := by rw [log_pow, log_exp]

private lemma list_loss (K : Type) [NontriviallyNormedField K]
    [LocalFld K] [IsUltrametricDist K] (n : ℕ) :
    Tendsto (fun k : ℕ => temp (Word K k)^2 * (2 * (n * (k : ℝ) ^ (0.94 : ℝ))))
      atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(1-0.94) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1-0.94)).comp tendsto_natCast_atTop_atTop
  have h' := h.const_mul (2 * n * (massUnit K)⁻¹)
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  change _ = (√(mass K k))⁻¹ ^2 * _
  have hm := massUnit_pos K
  rw [mass_linear, inv_pow, sq_sqrt (by positivity), neg_sub,
    rpow_sub (by positivity), rpow_one, mul_inv]
  ring

public theorem fuzz [PredictionResults] : Fuzz where
  predict K _ _ _ n ε he := by
    filter_upwards [(list_loss K n).eventually (gt_mem_nhds he)] with k hk
    intro _ C h A B D _ p q f hf t
    have ht : 0 ≤ t := temp_nonneg _
    have := h.cone
    have hp := predict_tag h.hasRate p.piece q.piece f
    simp only [one_mul, Port.piece_apply] at hp
    rw [h.tag_eq, h.tag_eq, h.pairing_embed, ← dilate_tag _ _ ht, ← dilate_tag _ _ ht,
      pairing_dilate _ _ ht, pairing_dilate_right _ _ ht, ← mul_assoc, ← sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
    rw [mul_sub]
    gcongr
    refine le_trans ?_ hk.le
    gcongr
    exact list_entropy k n _ hf

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
