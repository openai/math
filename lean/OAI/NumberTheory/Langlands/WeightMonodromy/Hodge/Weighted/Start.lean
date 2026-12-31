module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Receipt

/-!
# Bands on a geometric grid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Real _root_.Filter

variable (p : ℕ) [Fact p.Prime]

lemma p_one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

lemma base_one : 1 < (p : ℝ)^100 := one_lt_pow₀ (p_one p) (by decide)

lemma start_ge_one (m : ℕ) : 1 ≤ start p m := one_le_pow₀ (p_one p).le

lemma start_pos (m : ℕ) : 0 < start p m :=
  zero_lt_one.trans_le (start_ge_one ..)

omit [Fact p.Prime] in
lemma log_start (m : ℕ) : log (start p m) = 100 * log p * m := by
  rw [start, log_pow, Nat.cast_mul, Nat.cast_ofNat]; ring

lemma start_top : Tendsto (start p) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (base_one p)).congr
    (fun m => (pow_mul _ 100 m).symm)

lemma start_window (D : ℝ) :
    ∀ᶠ z in atTop, ∀ x ∈ Set.Icc (start p z) (D * start p z),
      log x ≤ 200 * log p * z := by
  filter_upwards [start_top p |>.eventually (eventually_ge_atTop D)] with z hz x hx
  have h := start_pos p z
  calc
    _ ≤ log (start p z * start p z) :=
      log_le_log (h.trans_le hx.1) (hx.2.trans (mul_le_mul_of_nonneg_right hz h.le))
    _ = _ := by rw [log_mul h.ne' h.ne', log_start]; ring

lemma trim_start {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ)
    {P : FinPlace ℚ → Prop} (h : ∀ᶠ v in primeDensityPlaces ℚ, P v) :
    ∀ᶠ z in atTop, Trim (start p z) D δ fun q => ∀ v, v.p = q → P v := by
  rw [eventually_primeDensityPlaces_iff] at h
  exact (start_top p).eventually (trim_density
    (h.mono fun q hq v hv => hq v hv (by rw [FinPlace.q_rat,hv])) hD hδ)

lemma Trim.relax {Y D δ δ' : ℝ} {P : Nat.Primes → Prop} (h : Trim Y D δ P)
    (hy : 0 ≤ Y) (hle : δ ≤ δ') : Trim Y D δ' P := by
  obtain ⟨s,h₁,h₂⟩ := h
  exact ⟨s,h₁.trans (mul_le_mul_of_nonneg_right hle hy),h₂⟩

variable {p}

lemma Core.trace_eq (c : Core p) (v : FinPlace ℚ) :
    c.j (c.trace v.p) = c.obs v * c.emb c.γ := by
  have hv : FinPlace.ratEquiv.symm v.p = v := FinPlace.ratEquiv.symm_apply_apply v
  rw [obs, div_mul_cancel₀ _ ((map_ne_zero _).mpr c.ne), trace, hv]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
