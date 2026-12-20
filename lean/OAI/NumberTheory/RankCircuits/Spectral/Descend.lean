module

public import OAI.NumberTheory.RankCircuits.Place.Divisor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open Divisor Matrix

variable {K N : Type*} [Field K]

section bill
variable [NumberField K]

omit [NumberField K] in
lemma cost_prod (s : Finset N) (x : N → K) (d : N → Divisor K)
    (h : ∀ i, (d i).Cost (x i)) :
    (∑ i ∈ s, d i).Cost (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => intro v; simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

variable [DecidableEq N] [Fintype N]

lemma cost_det (A : Matrix N N K) (d : N → Divisor K)
    (h : ∀ i j, (d j).Cost (A i j)) :
    ((∑ j, d j) + arch (Real.log (Fintype.card N).factorial)).Cost A.det := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← Finset.card_univ]
  apply cost_sum
  intro σ _
  have hprod := cost_prod Finset.univ (fun i => A (σ i) i) d (fun _ => h _ _)
  rcases Int.units_eq_one_or σ.sign with e | e <;> simpa [e]

lemma log_fact_le (n : ℕ) : Real.log n.factorial ≤ (n : ℝ)^2 := by
  apply le_trans (Real.log_le_log
    (by exact_mod_cast n.factorial_pos)
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast n.factorial_le_pow))
  rw [Real.log_pow, sq]
  gcongr
  exact Real.log_le_self (by positivity)

lemma ht_det (A : Matrix N N K) {B : ℝ} (h : ∀ i j, ht (A i j) ≤ B) :
    ht A.det ≤ (Fintype.card N:ℝ)^2 * (B+1) := by
  let d j := ∑ i, bill (A i j)
  calc
    _ ≤ _ := (cost_det A d fun i j => (cost_bill _).mono <|
      Finset.single_le_sum (f:=fun i => bill (A i j)) (fun _ _ => bill_nonneg _) <|
        Finset.mem_univ _).ht_le <|
        add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bill_nonneg _)
          (by rw [← map_zero arch]; exact arch_mono (log_nat_nonneg _))
    _ ≤ ∑ _ : N, ∑ _ : N, B + (Fintype.card N:ℝ)^2 := by
      simp only [deg_add, deg_sum, deg_arch, d, ← ht_eq]
      gcongr
      · apply h
      · apply log_fact_le
    _ = _ := by simp; ring

end bill

variable {J : Type*} [Fintype N] [Fintype J]

lemma exists_small_point [CharZero K] (L : J → N → K) (s : Finset N) :
    ∃ b : N → K, (∀ i, i ∉ s → b i = 0) ∧
      (∀ i, ∃ k : ℕ, k ≤ Fintype.card J ∧ b i = k) ∧
      (∀ j, (∃ i ∈ s, L j i ≠ 0) → L j ⬝ᵥ b ≠ 0) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp, fun _ => ⟨0, by simp⟩, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b, bs, br, bn⟩ := ih
    have ex : ∃ k : Fin (Fintype.card J + 1), ∀ j, L j i ≠ 0 →
        L j ⬝ᵥ b + L j i * (k.val:K) ≠ 0 := by
      by_contra! h
      choose j hn hz using h
      have inj : Function.Injective j := by
        intro k l e
        have ez := (hz k).trans (hz l).symm
        rw [e] at ez
        have := mul_left_cancel₀ (hn l) (add_left_cancel ez)
        ext; exact_mod_cast this
      simpa using Fintype.card_le_of_injective j inj
    obtain ⟨k, hk⟩ := ex
    refine ⟨b + Pi.single i (k.val:K), ?_, ?_, ?_⟩
    · intro i' h
      simp at h
      simp [bs _ h.2, h.1]
    · intro i'
      by_cases e : i' = i
      · exact ⟨_, Nat.le_of_lt_succ k.isLt, by simp [e, bs _ hi]⟩
      · simpa [e] using br i'
    · rintro j ⟨i', hi', ne⟩
      rw [dotProduct_add, dotProduct_single]
      by_cases nz : L j i ≠ 0
      · exact hk j nz
      · rcases Finset.mem_insert.mp hi' with rfl|hm
        · exact (nz ne).elim
        · simp [not_ne_iff.mp nz, bn j ⟨_, hm, ne⟩]

private lemma duality [DecidableEq N] (A : Matrix N N K) (h : A.det ≠ 0)
    (v b : N → K) :
    v ⬝ᵥ A.cramer b = Aᵀ.cramer v ⬝ᵥ b := by
  have ht := mulVec_cramer Aᵀ v
  rw [mulVec_transpose, det_transpose] at ht
  apply smul_right_injective _ h
  dsimp only
  rw [← smul_dotProduct, ← ht, ← dotProduct_mulVec, mulVec_cramer, dotProduct_smul]

variable {I : Type*} [NumberField K]

private lemma chooseBasis [DecidableEq N] {H : ℝ} (hH : 0 ≤ H)
    (u : I → N → K) (hu : ∀ i k, ht (u i k) ≤ H) :
    ∃ (A : Matrix N N K) (s : Finset N),
      A.det ≠ 0 ∧ (∀ k l, ht (A k l) ≤ H) ∧
      (∀ k ∉ s, A k ∈ Set.range u) ∧ (∀ i k, k ∈ s → Aᵀ.cramer (u i) k = 0) := by
  classical
  have h : ∃ r, ∃ (A : Matrix N N K) (s : Finset N), s.card = r ∧
      A.det ≠ 0 ∧ (∀ k l, ht (A k l) ≤ H) ∧ (∀ k ∉ s, A k ∈ Set.range u) := by
    refine ⟨_, 1, Finset.univ, rfl, by simp, ?_, by simp⟩
    intro k l
    rw [one_apply]
    split <;> simpa
  obtain ⟨A, s, hr, hd, ha, hm⟩ := Nat.find_spec h
  refine ⟨A, s, hd, ha, hm, fun i k hk => ?_⟩
  rw [cramer_transpose_apply]
  by_contra hn
  apply (hr ▸ Finset.card_erase_lt_of_mem hk).not_ge
  refine Nat.find_min' h ⟨_, s.erase k, rfl, hn, ?_, ?_⟩
  · intro k' l
    rw [updateRow_apply]
    split
    · apply hu
    · apply ha
  · intro k' hk'
    by_cases e : k' = k
    · exact ⟨i, funext fun l => by simp [updateRow_apply, e]⟩
    · have he : A.updateRow k (u i) k' = A k' :=
        funext fun l => by simp [updateRow_apply, e]
      rw [he]
      exact hm _ (fun h' => hk' (Finset.mem_erase.mpr ⟨e, h'⟩))

/-- Pull back a solution of homogeneous linear equations and disequations.
Needs no height bounds for the disequation rows. -/
lemma descend {C : Type*} [Field C] (φ : K →+* C)
    (u : I → N → K) (w : J → N → K)
    {H : ℝ} (hH : 0 ≤ H) (hu : ∀ i k, ht (u i k) ≤ H)
    (x : N → C)
    (hz : ∀ i, (φ ∘ u i) ⬝ᵥ x = 0)
    (hn : ∀ j, (φ ∘ w j) ⬝ᵥ x ≠ 0) :
    ∃ y : N → K, (∀ i, u i ⬝ᵥ y = 0) ∧ (∀ j, w j ⬝ᵥ y ≠ 0) ∧
      (∀ k, ht (y k) ≤
        (Fintype.card N:ℝ)^2 * (H + Real.log (Fintype.card J) + 1)) := by
  classical
  obtain ⟨A, s, hd, ha, hm, he⟩ := chooseBasis hH u hu
  obtain ⟨b, hb, hr, hg⟩ := exists_small_point (fun j => Aᵀ.cramer (w j)) s
  refine ⟨A.cramer b, ?_, ?_, ?_⟩
  · intro i
    rw [duality _ hd]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ s
    · rw [he _ _ hk, zero_mul]
    · rw [hb _ hk, mul_zero]
  · intro j
    rw [duality _ hd]
    apply hg
    let v := Aᵀ.cramer (w j)
    change ∃ k ∈ s, v k ≠ 0
    by_contra! h
    apply smul_ne_zero ((map_ne_zero φ).mpr hd) (hn j)
    have ht : v ᵥ* A = A.det • w j := by
      rw [← mulVec_transpose, show v = Aᵀ.cramer (w j) from rfl, mulVec_cramer, det_transpose]
    have ht' : φ ∘ v ᵥ* (A.map φ) = φ A.det • (φ ∘ w j) := funext fun l => by
      rw [← RingHom.map_vecMul, ht]
      simp
    rw [← smul_dotProduct, ← ht', ← dotProduct_mulVec]
    apply Finset.sum_eq_zero
    intro k _
    change φ (v k) * ((φ ∘ A k) ⬝ᵥ x) = 0
    by_cases hk : k ∈ s
    · rw [h k hk, map_zero, zero_mul]
    · obtain ⟨i, eq⟩ := hm k hk
      rw [← eq, hz, mul_zero]
  · intro k
    rw [cramer_apply]
    apply ht_det
    intro l k'
    rw [updateCol_apply]
    split
    · obtain ⟨n, le, eq⟩ := hr l
      rw [eq, ht_natCast]
      refine le_add_of_nonneg_of_le hH ?_
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simpa using log_nat_nonneg (Fintype.card J)
      · exact Real.log_le_log (by positivity) (by exact_mod_cast le)
    · exact le_add_of_le_of_nonneg (ha _ _) (log_nat_nonneg _)

end OAI.NumberTheory.RankCircuits.Spectral
