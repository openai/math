module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.CodecTest.Collision
public import OAI.ArithmeticGeometry.Langlands.Packing

/-!
# Recovering arithmetic coefficients

From failure of injectivity on high digits, produce good number-field approximants. The case of a fixed exponent recovers the tested coefficient exactly.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.CodecTest

open ArithmeticGeometry.Langlands

open NumberField Module Filter

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K)

local notation "p" => (resChar K : ℕ)

structure Approximant (b B n : ℕ) (z : integers K) where
  u : 𝓞 E
  v : 𝓞 E
  u_le : house (u : E) ≤ 2 * c.C * c.base ^ B
  v_le : house (v : E) ≤ 2 * c.C * c.base ^ b
  red_u : c.red n u = Word.mk n z * c.red n v
  red_v : c.red b v ≠ 0

variable {c} {b B n : ℕ} {z : integers K}

private lemma house_sub {b : ℕ} (x y : Word K b) :
    house ((c.τ x : E) - c.τ y) ≤ 2 * c.C * c.base ^ b := by
  rw [two_mul, add_mul]
  exact (House.house_sub_le ..).trans (add_le_add (c.house_τ _) (c.house_τ _))

lemma Collision.approximant (h : Collision c b B n z) (hle : B ≤ n) :
    Nonempty (Approximant c b B n z) := by
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp (h hle)
  let g (x : Word K b) := Word.mk n z * c.shift n x
  let f x := c.τ (Word.reduce hle (g x))
  change g x - c.red n (f x) = g y - c.red n (f y) at hxy
  refine ⟨⟨f x - f y, c.τ x - c.τ y, house_sub .., house_sub .., ?_, by simpa [sub_eq_zero]⟩⟩
  rw [map_sub, map_sub, mul_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp hxy).symm

namespace Approximant

variable (h : Approximant c b B n z)

lemma v_ne : h.v ≠ 0 := fun he => h.red_v (by rw [he, map_zero])

lemma v_ne' : (h.v : E) ≠ 0 := fun he => h.v_ne (Subtype.ext he)

noncomputable def frac : E := h.u / (h.v : E)

lemma error : ‖c.emb h.frac - (z : K)‖ ≤ (p : ℝ) ^ b / (p : ℝ) ^ n := by
  have he : ‖c.emb h.u - (z : K) * c.emb h.v‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
    apply (Word.mk_eq (x := c.int h.u) (y := z * c.int h.v)).mp
    rw [map_mul]
    exact h.red_u
  have hv : ((p : ℝ) ^ b)⁻¹ ≤ ‖c.emb h.v‖ :=
    (not_le.mp ((c.red_eq_zero _).not.mp h.red_v)).le
  have hp : 0 < p := (resChar K).prop.pos
  rw [frac, map_div₀, div_sub' ((map_ne_zero c.emb).mpr h.v_ne'), norm_div, mul_comm]
  exact (div_le_div₀ (by positivity) he (by positivity) hv).trans_eq (inv_div_inv ..)

lemma red_of_le {m : ℕ} (hle : m ≤ n) :
    c.red m h.u = Word.mk m z * c.red m h.v := by
  simpa using congrArg (Word.reduce hle) h.red_u

lemma frac_eq (a d : 𝓞 E) (hd : (d : E) ≠ 0)
    (ha : c.red n a = Word.mk n z * c.red n d)
    (hb : 2 * c.C * c.base ^ B * house (d : E) +
      house (a : E) * (2 * c.C * c.base ^ b) < c.base ^ n) :
    h.frac = a / (d : E) := by
  have he : h.u * d - a * h.v = 0 := by
    by_contra hne
    have hz : c.red n (h.u * d - a * h.v) = 0 := by
      rw [map_sub, map_mul, map_mul, h.red_u, ha, mul_right_comm, sub_self]
    refine (c.spacing hz hne).not_gt (lt_of_le_of_lt ?_ hb)
    exact (House.house_sub_le ..).trans (add_le_add
      ((house_mul_le ..).trans (mul_le_mul_of_nonneg_right h.u_le (house_nonneg _)))
      ((house_mul_le ..).trans (mul_le_mul_of_nonneg_left h.v_le (house_nonneg _))))
  rw [frac, div_eq_div_iff h.v_ne' hd]
  exact congrArg Subtype.val (sub_eq_zero.mp he)

lemma frac_eq_of_bound (a d : 𝓞 E) (hd : (d : E) ≠ 0)
    (ha : c.red n a = Word.mk n z * c.red n d)
    {T : ℝ} (hua : house (a : E) ≤ T) (hud : house (d : E) ≤ T)
    (hle : b ≤ B) (hb : (4 * c.C * T) * c.base ^ B < c.base ^ n) :
    h.frac = a / (d : E) := by
  have hpos := c.C_pos
  have hp := c.base_pos
  have ht := (house_nonneg _).trans hua
  apply h.frac_eq a d hd ha
  calc
    _ ≤ 2 * c.C * c.base ^ B * T + T * (2 * c.C * c.base ^ B) := by
      gcongr
      exact c.one_lt_base.le
    _ < _ := by convert hb using 1; ring

end Approximant

/-- For large precision ratio N, the spacing criterion with exponential bounds is
automatic for every positive b. -/
lemma eventually_precision (c : Codec E K) (B : ℕ) (T R : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ (N : ℕ) in atTop, ∀ b : ℕ, 0 < b →
      4 * c.C * (T * R ^ b) * c.base ^ (B * b) < c.base ^ (N * b) := by
  let k := 4 * c.C * T
  have hpos := c.C_pos
  have hp := c.base_pos
  have hk : 0 ≤ k := by unfold k; positivity
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt c.one_lt_base).eventually
    (eventually_gt_atTop ((1 + k) * R * c.base ^ B))] with N hN b hb
  rw [pow_mul, pow_mul, ← mul_assoc (4 * c.C)]
  calc
    _ ≤ (1 + k) ^ b * R ^ b * (c.base ^ B) ^ b := by
      gcongr
      exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) hb.ne')
    _ < _ := by rw [← mul_pow, ← mul_pow]; exact pow_lt_pow_left₀ hN (by positivity) hb.ne'

lemma recover_of_collision (k : ℕ) (hk : k ≠ 0)
    (h : ∀ᶠ (N : ℕ) in atTop, ∀ᶠ (t : ℕ) in atTop,
       Collision c (t ^ k) (t ^ k) (N * t ^ k) z) :
    ∃ a : E, c.emb a = z := by
  have hpos := c.C_pos
  have hp := c.base_pos
  obtain ⟨N, hN, hn, hz⟩ := ((eventually_ge_atTop 2).and
    ((eventually_precision c 1 (2 * c.C) (c.base ^ (2 ^ k)) (by positivity)
      (by positivity)).and h)).exists
  let A (t : ℕ) := Approximant c (t ^ k) (t ^ k) (N * t ^ k) z
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and hz)
  have hs (t) (ht : t₀ ≤ t) : Nonempty (A t) :=
    (ht₀ t ht).2.approximant (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨q⟩ := hs t₀ le_rfl
  have step {t u} (ht : 0 < t) (htu : t ≤ u) (hut : u ≤ 2 * t)
      (a : A t) (b : A u) : a.frac = b.frac := by
    apply a.frac_eq_of_bound _ _ b.v_ne' (b.red_of_le (by gcongr)) b.u_le b.v_le le_rfl
    have hx := hn (t ^ k) (by positivity)
    rw [one_mul, ← pow_mul, ← mul_pow] at hx
    apply lt_of_le_of_lt _ hx
    gcongr
    exact c.one_lt_base.le
  have stable (t) (ht : t₀ ≤ t) : ∃ a : A t, q.frac = a.frac := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨q, rfl⟩
    | succ t ht ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b⟩ := hs (t + 1) (by omega)
      have ht' := (ht₀ t ht).1
      exact ⟨b, ha.trans (step ht' (by omega) (by omega) a b)⟩
  refine ⟨q.frac, ?_⟩
  have hp' : (1 : ℝ) < p := by exact_mod_cast (resChar K).prop.one_lt
  have hp0 := lt_trans zero_lt_one hp'
  have hpN : (p : ℝ) / (p : ℝ) ^ N < 1 := by
    rw [div_lt_one (by positivity)]
    simpa using pow_lt_pow_right₀ hp' (show 1 < N by omega)
  rw [← sub_eq_zero, ← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  refine ge_of_tendsto ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity) hpN).comp (tendsto_pow_atTop hk)) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  obtain ⟨a, ha⟩ := stable t ht
  simpa only [Function.comp_apply, div_pow, ← pow_mul, ha] using a.error

lemma Profile.recover {r : ℕ} {z : ℕ → integers K} (h : Profile c r z) (j : ℕ) :
    ∃ a : E, c.emb a = z j :=
  recover_of_collision 100 (by decide) (by simpa using h 0 j)

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.CodecTest
