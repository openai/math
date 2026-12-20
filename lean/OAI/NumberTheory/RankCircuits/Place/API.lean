module

public import OAI.NumberTheory.RankCircuits.Place.Frobenius
public import OAI.NumberTheory.RankCircuits.Place.Divisor
public import OAI.NumberTheory.RankCircuits.Analytic.Hartley

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter Real

def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + log (finrank ℚ K))^2 + rdLog K

class PlaceAPI : Prop where
  /-- Nonzero simultaneous approximation at arbitrary targets. -/
  approx {K : Type} [Field K] [NumberField K] (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w) :
    ∃ x ≠ 0, ∀ v : Place K, v.abs (x - b v) ≤ exp (a v)
  unram_iff {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1
  unram_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val : ℝ)⁻¹

  frobeniusAt_spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    IsFrobenius v (frobeniusAt v)
  eq_frobeniusAt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v
  frobeniusAt_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) (x : K) :
    ‖v (frobeniusAt v x)‖ = ‖v x‖
  diffLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    diffLog K p ≤ log p.val - log ‖(finrank ℚ K : Cp p)‖
  rdLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ log (finrank ℚ K) + ∑ p ∈ s, log p.val
  /-- Unboundedly many primes with a residue-degree-one prime. -/
  exists_split (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

lemma diffLog_nonneg (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    0 ≤ diffLog K p := by
  rw [diffLog, cp_norm_int]
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) (Padic.norm_int_le_one _)))
    (by positivity)

lemma Unram.diffLog_eq (h : Unram K p) : diffLog K p = 0 := by
  rw [diffLog, cp_norm_int_unit.mpr h]; simp

lemma cofinite_unram (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite, Unram K p := by
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact cp_norm_nat_unit.mp hp

lemma rdLog_sum (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K = ∑ p ∈ s, diffLog K p := by
  have h := rat_product_formula (discr K)
  simp only [Rat.cast_intCast] at h
  rw [finsum_eq_sum_of_support_subset _ (s := s)] at h
  · rw [rdLog, eq_neg_of_add_eq_zero_left h]
    simp [diffLog, ← Finset.sum_div]
  · intro p hp
    by_contra hn
    exact hp (by beta_reduce; rw [cp_norm_int_unit.mpr (hs p hn), log_one])


section
variable {F : Type} [Field F] [NumberField F] [PlaceAPI]

lemma Divisor.small (a : Divisor F) (ha : adelicCost F ≤ a.deg) :
    ∃ x ≠ 0, a.Cost x := by
  simpa only [Cost, sub_zero] using PlaceAPI.approx a ha (fun _ => 0) (by simp) (by simp)

lemma exists_num_den (x : F) :
    ∃ a b : 𝓞 F, b ≠ 0 ∧ (a:F) = b * x ∧
      (∀ σ : Arch F, ‖σ a‖ ≤ exp (ht x + adelicCost F)) ∧
      (∀ σ : Arch F, ‖σ b‖ ≤ exp (ht x + adelicCost F)) := by
  let r := ht x + adelicCost F
  obtain ⟨b,hb,h⟩ := (Divisor.arch r - Divisor.bill x).small (by simp [r, Divisor.ht_eq])
  have hbx := h.mul (Divisor.cost_bill x)
  rw [sub_add_cancel, Divisor.cost_arch] at hbx
  have hb' := Divisor.cost_arch.mp (h.mono (sub_le_self _ (Divisor.bill_nonneg x)))
  refine ⟨⟨_,hbx.1⟩, ⟨_,hb'.1⟩, ?_, rfl, hbx.2, hb'.2⟩
  exact fun hn => hb (congrArg Subtype.val hn)

end

end OAI.NumberTheory.RankCircuits
