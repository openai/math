module

public import OAI.NumberTheory.RankCircuits.Modular.Expansion
public import OAI.NumberTheory.RankCircuits.Modular.Calculus
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Expansion at asymptotic rates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

open Filter

private lemma slow0 (k s : ℕ) :
    ∀ᶠ n : ℕ in atTop, (k*n)^s ≤ 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt s one_lt_two).const_mul ((k:ℝ)^s)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n a
  change (k:ℝ)^s * ((n:ℝ)^s / 2^n) < 1 at a
  rw [← mul_div_assoc, ← mul_pow, div_lt_one (by positivity)] at a
  exact_mod_cast a.le

private lemma slow (k s : ℕ) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (2*(k*n+1))^s ≤ 2^(n/r) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (slow0 (2*(k*r*2+1)) s)
  filter_upwards [eventually_ge_atTop ((N+1)*r)] with n hn
  have a : N+1 ≤ n/r := (Nat.le_div_iff_mul_le hr).mpr hn
  have b : n ≤ r*(2*(n/r)) :=
    (Nat.lt_mul_div_succ n hr).le.trans (Nat.mul_le_mul_left _ (by omega))
  have c := Nat.mul_le_mul_left k b
  refine (Nat.pow_le_pow_left ?_ s).trans (hN (n/r) (by omega))
  rw [mul_assoc 2 (k*r*2+1), add_mul, mul_assoc (k*r), mul_assoc k]
  omega

private lemma count (k m s : ℕ) {a : ℕ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      2^(n/(a*3)) * (2*(k*n)+1)^s + 2*(m*n+1) ≤ 2^(n/a) := by
  have h : 0 < a*3 := by omega
  filter_upwards [slow k s h, slow m 1 h, eventually_ge_atTop a] with n h₁ h₂ hn
  rw [pow_one] at h₂
  let r := n/(a*3)
  calc
    _ ≤ 2^(r+r) + 2^(r+r) := by
      apply Nat.add_le_add
      · rw [pow_add]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) s).trans h₁)
      · exact h₂.trans (pow_le_pow_right₀ one_le_two (Nat.le_add_right ..))
    _ ≤ _ := by
      have hna : 1 ≤ n/a := (Nat.le_div_iff_mul_le ha).mpr (by simpa)
      rw [← mul_two, ← pow_succ]
      apply pow_le_pow_right₀ one_le_two
      unfold r
      rw [← Nat.div_div_eq_div_mul]
      omega

lemma asymptotic_expansion (S : Type) [Fintype S] (k b c d : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ v : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ {X Y : Type} [Fintype Y] {L : Layout S X} {M : Layout S Y}
        {t : X → ℤ} {u : Y → ℤ},
        Approx (b*n) (k*n) (n/(a*3)) L (fun x => t x) M (fun y => u y) →
        (∀ x, |t x| ≤ 2^(c*n)) → (∀ y, |u y| ≤ 2^(c*n)) →
        Fintype.card Y ≤ 2^(d*n) →
        ∃ P : Expansion L t M u (b*n),
          Fintype.card P.I ≤ 2^(n/a) ∧ ∀ i, |P.e i| ≤ (v*n:ℕ) := by
  let m := k*Fintype.card S+c+d+3
  refine ⟨b+m, ?_⟩
  filter_upwards [count k m (Fintype.card S) ha, eventually_ge_atTop 1]
    with n hc hn X Y _ L M t u h ht hu hd
  obtain ⟨P,hc',he⟩ := h.expansion (m := m*n) ht hu hd (by
    unfold m
    rw [add_mul, add_mul, add_mul, mul_right_comm k _ n]
    have := Nat.div_le_self n (a*3)
    omega)
  exact ⟨P, hc'.trans hc, by rw [add_mul]; exact he⟩

variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}
  {t : X → ℤ} {u : Y → ℤ}

lemma tpow_abs {c : ℤ} (ht : ∀ x, |t x| ≤ c)
    (n : ℕ) (x : Fin n → X) : |tpow t n x| ≤ c^n := by
  rw [tpow_apply, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => ht (x i))).trans (by simp)

lemma cast_tpow (t : X → ℤ) (n : ℕ) :
    (fun x => ((tpow t n x : ℤ) : ℚ)) = tpow (fun x => (t x : ℚ)) n := by
  funext x
  simp only [tpow_apply, Int.cast_prod]

private lemma ibound [Finite X] (t : X → ℤ) : ∃ c : ℕ, ∀ x, |t x| ≤ 2^c := by
  obtain ⟨c,hc⟩ := bound_exists (fun x => (t x : ℚ))
  exact ⟨c, fun x => by exact_mod_cast hc x⟩

theorem Comparison.expansion [Fintype S] [Finite X] [Fintype Y]
    (h : Comparison L (fun x => t x) M (fun y => u y))
    (b : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ v : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ P : Expansion (L.pow n) (tpow t n) (M.pow n) (tpow u n) (b*n),
        Fintype.card P.I ≤ 2^(n/a) ∧ ∀ i, |P.e i| ≤ (v*n:ℕ) := by
  let := Fintype.ofFinite X
  obtain ⟨c,hc⟩ := ibound (Sum.elim t u)
  obtain ⟨k,hk⟩ := h.get b (show 0 < a*3 by omega)
  obtain ⟨v,hv⟩ := asymptotic_expansion S k b c (Fintype.card Y) ha
  refine ⟨v, ?_⟩
  filter_upwards [hv,hk] with n hv hk
  apply hv _ _ _ (card_words Y n)
  · rw [cast_tpow, cast_tpow]; exact hk
  · rw [pow_mul]; exact tpow_abs (fun x => hc (.inl x)) n
  · rw [pow_mul]; exact tpow_abs (fun y => hc (.inr y)) n

end OAI.NumberTheory.RankCircuits.Modular
