module

public import OAI.NumberTheory.RankCircuits.Place.Inertia

/-! # Uniformizers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Real

def padRadius (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  exp (-log p.val / padE K p)

lemma padRadius_pos : 0 < padRadius K p := exp_pos _

variable [IsGalois ℚ K]

lemma padRadius_lt : padRadius K p < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.prop.one_lt)))
    (by exact_mod_cast (padE_pos (K := K) (p := p))))

lemma padRadius_pow : padRadius K p ^ padE K p = ‖(p.val : Cp p)‖ := by
  have he : (padE K p : ℝ) ≠ 0 := by exact_mod_cast (padE_pos (K := K) (p := p)).ne'
  rw [padRadius, ← exp_nat_mul, mul_div_cancel₀ _ he, exp_neg, exp_log, cp_norm_p]
  exact_mod_cast p.prop.pos


lemma padCenter_factor (v : FinEmb K p) :
    ∃ I, Ideal.span {(p.val : 𝓞 K)} = padCenter v ^ padE K p * I ∧ ¬ I ≤ padCenter v := by
  have m : (padBase p).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p.val : 𝓞 K)} := by
    simp [padBase, Ideal.map_span]
  have hn : (padBase p).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by rw [m]; simp [p.prop.ne_zero]
  have hu : ¬ IsUnit (padCenter v) := by rw [Ideal.isUnit_iff]; exact Ideal.IsPrime.ne_top inferInstance
  rw [padE, Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ),
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hn, ← m]
  simp only [← Ideal.dvd_iff_le]
  exact (FiniteMultiplicity.of_not_isUnit hu hn).exists_eq_pow_mul_and_not_dvd

lemma le_padRadius_int (v : FinEmb K p) (x : 𝓞 K) (hx : x ∈ padCenter v) :
    ‖v x‖ ≤ padRadius K p := by
  obtain ⟨I,hi,hn⟩ := padCenter_factor v
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ I, y ∉ padCenter v := Set.not_subset.mp hn
  rw [mem_padCenter, not_lt] at hy'
  have hz : x ^ padE K p * y ∈ Ideal.span {(p.val : 𝓞 K)} :=
    hi.symm ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) hy
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hz
  apply le_of_pow_le_pow_left₀ (padE_pos (K := K) (p := p)).ne' padRadius_pos.le
  rw [padRadius_pow]
  have h := congrArg (fun t : 𝓞 K => ‖v t‖) hz
  simp [norm_mul] at h
  calc
    _ ≤ _ * ‖v y‖ := le_mul_of_one_le_right (by positivity) hy'
    _ ≤ _ := h.le.trans (mul_le_of_le_one_right (norm_nonneg _) (finEmb_norm_le_one ..))

lemma exists_uniform_int (v : FinEmb K p) :
    ∃ x : 𝓞 K, ‖v x‖ = padRadius K p := by
  by_contra! hn
  have h : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ padCenter v ^ n, ‖v (x : 𝓞 K)‖ < padRadius K p ^ n := by
    intro n hp
    induction n, Nat.pos_of_ne_zero hp using Nat.le_induction with
    | base => simpa only [pow_one] using fun x hx => (le_padRadius_int v x hx).lt_of_ne (hn x)
    | succ n hp ih =>
      rw [pow_succ, pow_succ]
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy z hz
        have := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ih (by omega) y hy)
          (le_padRadius_int v z hz) (norm_nonneg _) padRadius_pos
        simpa [norm_mul] using this
      · intro y z h₁ h₂
        change ‖v (↑y + ↑z)‖ < _
        rw [map_add]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..) (max_lt h₁ h₂)
  obtain ⟨I,hi,_⟩ := padCenter_factor v
  have m : (p.val : 𝓞 K) ∈ padCenter v ^ padE K p :=
    (Ideal.mul_le_left (J := I)) (by rw [← hi]; exact Ideal.mem_span_singleton_self _)
  simpa [padRadius_pow] using h _ padE_pos.ne' _ m

lemma le_padRadius (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ padRadius K p := by
  obtain ⟨y,hy,_⟩ := weak_single v x hx.le (fun _ => padRadius K p) (fun _ => padRadius_pos)
  have hy' : y ∈ padCenter v := by
    rw [mem_padCenter, ← sub_add_cancel (v y) (v x)]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
      (max_lt ((hy v rfl).trans padRadius_lt) hx)
  rw [← sub_add_cancel (v x) (v y)]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_sub_rev]
  exact max_le (hy v rfl).le (le_padRadius_int v y hy')

lemma Unram.le_inv_p (h : Unram K p) (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val : ℝ)⁻¹ := by
  rw [← cp_norm_p, ← padRadius_pow (K := K), unram_iff_padE.mp h, pow_one]
  exact le_padRadius v hx


lemma cp_norm_eq_of_sub_lt {x y : Cp p} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · rw [← sub_add_cancel x y]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le le_rfl)
  · have h' := IsUltrametricDist.norm_add_le_max (y - x) x
    rw [sub_add_cancel, norm_sub_rev] at h'
    exact (le_max_iff.mp h').resolve_left h.not_ge

lemma exists_uniform_all (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, ‖v x‖ = padRadius K p := by
  let f (u : AbsoluteValue K ℝ) := Classical.epsilon fun x : 𝓞 K => u x = padRadius K p
  have hf (v : FinEmb K p) : ‖v (f (padAV v))‖ = padRadius K p :=
    Classical.epsilon_spec (exists_uniform_int v)
  obtain ⟨x,hx⟩ := weak_int (fun v : FinEmb K p => f (padAV v)) (by intros _ _ h; rw [h])
    (fun _ => finEmb_norm_le_one ..) _ (fun _ => padRadius_pos (K := K) (p := p))
  exact ⟨x, fun v => (cp_norm_eq_of_sub_lt ((hx v).trans_eq (hf v).symm)).trans (hf v)⟩

end OAI.NumberTheory.RankCircuits
