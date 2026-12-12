module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Entropy
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits

/-!
# Boundary estimates for uniform digits

A sufficiently small displacement of a uniform digit agrees germwise with
the actual displacement. Uniformity before and after a small shift also
controls the wrap around the boundary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Filter Topology

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation in
lemma ent_bool (μ : Law Bool) : μ.ent = Real.binEntropy (μ.weight true) := by
  have h := μ.avg_eq_sum (fun _ => (1 : ℝ)) (Finset.subset_univ _)
  simp at h
  have w : μ.weight false = 1 - μ.weight true := by linarith
  rw [Law.ent, μ.avg_eq_sum _ (Finset.subset_univ _)]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [Real.negMulLog, w]
  ring

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation in
lemma shannon_bool {X : Type} [Alphabet X] (p : X → Bool) :
    shannon p = Real.binEntropy
      (Nat.card {x // p x = true} / (Nat.card X : ℝ)) := by
  rw [shannon, Law.H, ent_bool, weight_map_unif]

variable {A : ℕ → Type} [∀ n, Alphabet (A n)] {b r : ℕ → ℕ}

/-- A negligible zone near an edge, in bits of varying width. -/
def SmallBoundary (b r : ℕ → ℕ) : Prop :=
  Tendsto (fun n => (r n : ℝ) / 2 ^ b n) gridFilter (𝓝 0)

lemma SmallBoundary.valid (h : SmallBoundary b r) :
    ∀ᶠ n in gridFilter, 3 * r n < 2 ^ b n := by
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1/3 by norm_num))] with n hn
  have := (div_lt_iff₀ (by positivity)).mp hn
  exact_mod_cast (show 3 * (r n : ℝ) < 2 ^ b n by linarith)

lemma SmallBoundary.agree (h : SmallBoundary b r) {f : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (p : ∀ n, Bits (b n) → Bool)
    (hp : ∀ n, Nat.card {x // p n x = true} ≤ r n) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, p n (f n (x.1 n)) = p n (f n (x.2 n)) := by
  have s : Tendsto (fun n => (Nat.card {x // p n x = true} : ℝ) /
      Nat.card (Bits (b n))) gridFilter (𝓝 0) := by
    simp only [Nat.card_zmod, Nat.cast_pow, Nat.cast_ofNat]
    refine squeeze_zero (fun _ => by positivity) (fun n => ?_) h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hp n)) (by positivity)
  refine (tendsto_germ f hf).eventually (agree_of_small p ?_)
  simp_rw [shannon_bool]
  exact Real.binEntropy_zero ▸ (Real.binEntropy_continuous.tendsto 0).comp s

private lemma left_card (b t : ℕ) :
    Nat.card {x : Bits b // decide (x.val < t) = true} ≤ t := by
  let f (x : {x : Bits b // decide (x.val < t) = true}) : Fin t :=
    ⟨x.1.val, of_decide_eq_true x.2⟩
  refine (Nat.card_le_card_of_injective f (fun x y e => ?_)).trans_eq (Nat.card_fin _)
  exact Subtype.ext (ZMod.val_injective _ (congrArg Fin.val e))

private lemma right_card (b t : ℕ) :
    Nat.card {x : Bits b // decide (2 ^ b ≤ x.val + t) = true} ≤ t := by
  let f (x : {x : Bits b // decide (2 ^ b ≤ x.val + t) = true}) : Fin t :=
    ⟨2 ^ b - x.1.val - 1, by
      have := of_decide_eq_true x.2
      have := ZMod.val_lt x.1
      omega⟩
  refine (Nat.card_le_card_of_injective f (fun x y e => ?_)).trans_eq (Nat.card_fin _)
  have he : 2 ^ b - x.1.val - 1 = 2 ^ b - y.1.val - 1 := congrArg Fin.val e
  have := ZMod.val_lt x.1
  have := ZMod.val_lt y.1
  exact Subtype.ext (ZMod.val_injective _ (by omega))

private lemma wrap {b t : ℕ} (ht : 3 * t < 2 ^ b)
    (x y : Bits b) (z : ℤ) (hz : |z| ≤ t) (e : (z : Bits b) = x - y) :
    (x.val : ℤ) - y.val - z =
      if x.val < t ∧ 2 ^ b ≤ y.val + t then -((2 ^ b : ℕ) : ℤ)
      else if y.val < t ∧ 2 ^ b ≤ x.val + t then (2 ^ b : ℕ)
      else 0 := by
  have h : ((2 ^ b : ℕ) : ℤ) ∣ (x.val : ℤ) - y.val - z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [e])
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [abs_le] at hz
  split_ifs
  · exact sub_eq_zero.mp <| Int.eq_zero_of_abs_lt_dvd (dvd_sub h (dvd_neg.mpr dvd_rfl)) (by rw [abs_lt]; omega)
  · exact sub_eq_zero.mp <| Int.eq_zero_of_abs_lt_dvd (dvd_sub h dvd_rfl) (by rw [abs_lt]; omega)
  · exact Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)

private lemma edge (h : SmallBoundary b r) {f : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter,
      ((f n (x.1 n)).val < r n ↔ (f n (x.2 n)).val < r n) ∧
      (2 ^ b n ≤ (f n (x.1 n)).val + r n ↔ 2 ^ b n ≤ (f n (x.2 n)).val + r n) := by
  filter_upwards [
    h.agree hf (fun n a => decide (a.val < r n)) (fun _ => left_card ..),
    h.agree hf (fun n a => decide (2 ^ b n ≤ a.val + r n)) (fun _ => right_card ..)]
    with x hx hx'
  simpa using hx.and hx'

lemma SmallBoundary.straight (h : SmallBoundary b r) {f : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z : ℤ, |z| ≤ r n →
      (z : Bits (b n)) = f n (x.1 n) - f n (x.2 n) →
      ((f n (x.1 n)).val : ℤ) - (f n (x.2 n)).val = z := by
  filter_upwards [edge h hf] with x hx
  filter_upwards [hx, h.valid] with n he hn z hz e
  rw [← sub_eq_zero, wrap hn _ _ z hz e]
  split_ifs
  · omega
  · omega
  · rfl

lemma SmallBoundary.wrap_eq (h : SmallBoundary b r) {f g : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (hg : ∀ᶠ n in gridFilter, Fair (g n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z z' : ℤ, |z| ≤ r n → |z'| ≤ r n →
      (z : Bits (b n)) = f n (x.1 n) - g n (x.1 n) →
      (z' : Bits (b n)) = f n (x.2 n) - g n (x.2 n) →
      ((f n (x.1 n)).val : ℤ) - (g n (x.1 n)).val - z =
        ((f n (x.2 n)).val : ℤ) - (g n (x.2 n)).val - z' := by
  filter_upwards [edge h hf, edge h hg] with x hx hx'
  filter_upwards [hx, hx', h.valid] with n he he' hn z z' hz hz' e e'
  rw [wrap hn _ _ z hz e, wrap hn _ _ z' hz' e']
  simp only [he.1, he.2, he'.1, he'.2]

lemma SmallBoundary.pow {b k : ℕ → ℕ} (h : Tendsto (fun n => b n - k n) gridFilter atTop) :
    SmallBoundary b (fun n => 2 ^ k n) := by
  refine (tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp h)).congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  simp [pow_sub₀ (2 : ℝ) (by norm_num) (show k n ≤ b n by omega), div_eq_mul_inv]

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
