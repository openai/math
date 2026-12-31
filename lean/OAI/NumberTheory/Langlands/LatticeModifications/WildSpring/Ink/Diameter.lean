module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Parameters for a wild tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring

open Polynomial IntermediateField IsUltrametricDist

variable {k K : Type} [Field k] [NormedField K] [Algebra k K]
    [IsUltrametricDist K]

/-- Residue field with a coefficient section. -/
structure Ink (k K : Type) [Field k] [NormedField K] [Algebra k K] : Prop where
  unit (a : k) (ha : a ≠ 0) : ‖algebraMap k K a‖ = 1
  residue {x : K} (hx : ‖x‖ ≤ 1) : ∃ a : k, ‖x - algebraMap k K a‖ < 1

namespace Ink

variable (I : Ink k K)
include I

lemma peak {x : K} (h : Function.Injective fun n : ℕ ↦ ‖x‖ ^ n) {f : k[X]} (hf : f ≠ 0) :
    ∃ n : ℕ, ‖aeval x f‖ = ‖x‖ ^ n ∧
      ∀ m ∈ f.support, ‖x‖ ^ m ≤ ‖aeval x f‖ := by
  let z (m : ℕ) := algebraMap k K (f.coeff m) * x ^ m
  have hz m (hm : m ∈ f.support) : ‖z m‖ = ‖x‖ ^ m := by
    rw [norm_mul, I.unit _ (mem_support_iff.mp hm), one_mul, norm_pow]
  have S := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hf)
  rw [show aeval x f = ∑ m ∈ f.support, z m by rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def],
    norm_sum_eq_sup'_of_pairwise_ne S (by
      intro i hi j hj hij
      rw [hz i hi, hz j hj]
      exact h.ne hij)]
  obtain ⟨n,hn,e⟩ := Finset.exists_mem_eq_sup' S (fun m ↦ ‖z m‖)
  exact ⟨n, e.trans (hz n hn), fun m hm ↦
    (hz m hm).symm.le.trans (Finset.le_sup' (fun i ↦ ‖z i‖) hm)⟩

lemma gap {t : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    {x : K} (hx : x ∈ k⟮t⟯) (hx' : ‖x‖ < 1) : ‖x‖ ≤ ‖t‖ := by
  obtain ⟨a,b,rfl⟩ := (mem_adjoin_simple_iff k x).mp hx
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have h := pow_right_strictAnti₀ ht ht'
  obtain ⟨m,hm,-⟩ := I.peak h.injective ha
  obtain ⟨n,hn,-⟩ := I.peak h.injective hb
  rw [norm_div, hm, hn] at hx' ⊢
  have hnm : n < m := lt_of_not_ge fun h' ↦
    ((div_lt_one (pow_pos ht n)).mp hx').not_ge (h.antitone h')
  rw [div_le_iff₀ (pow_pos ht n), ← pow_succ']
  exact h.antitone hnm

lemma sep {t : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    {a b x y : K} (ha : a ∈ k⟮t⟯) (hb : b ∈ k⟮t⟯) (ha₀ : a ≠ 0)
    (hx : ‖t‖ ≤ ‖x‖) (hxy : ‖x‖ < ‖y‖) (hy : ‖y‖ < 1) :
    ‖a * x‖ ≠ ‖b * y‖ := by
  rw [norm_mul, norm_mul]
  intro h
  have y₀ := (ht.trans_le hx).trans hxy
  have a₀ := norm_pos_iff.mpr ha₀
  have e : ‖b/a‖ = ‖x‖ / ‖y‖ := by
    rw [norm_div, div_eq_div_iff a₀.ne' y₀.ne', ← h, mul_comm]
  have e₁ : ‖b/a‖ < 1 := by rwa [e, div_lt_one y₀]
  have e₂ : ‖t‖ < ‖b/a‖ := by
    rw [e, lt_div_iff₀ y₀]
    exact (mul_lt_of_lt_one_right ht hy).trans_le hx
  exact e₂.not_ge (I.gap ht ht' (div_mem hb ha) e₁)

lemma finite {t : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (L : IntermediateField k⟮t⟯ K) [FiniteDimensional k⟮t⟯ L]
    {J : Type} (v : J → L)
    (hv : ∀ j, ‖(v j : K)‖ ∈ Set.Ico ‖t‖ 1)
    (hi : Function.Injective fun j ↦ ‖(v j : K)‖) : Finite J := by
  classical
  suffices LinearIndependent k⟮t⟯ v from this.finite
  refine linearIndependent_iff'.mpr ?_
  intro s a ha j hj
  by_contra h
  let u := s.filter fun i ↦ a i ≠ 0
  have hju : j ∈ u := Finset.mem_filter.mpr ⟨hj,h⟩
  have hu {i} (hi : i ∈ u) : (a i : K) ≠ 0 := by
    exact_mod_cast (Finset.mem_filter.mp hi).2
  let w i : K := ↑(a i) * ↑(v i)
  have he : ∑ i ∈ u, w i = 0 := by
    have hsum : ∑ i ∈ u, a i • v i = 0 := by
      rw [Finset.sum_filter_of_ne,ha]
      exact fun i _ h e ↦ h (by rw [e, zero_smul])
    change ∑ i ∈ u, L.val (a i • v i) = 0
    rw [← map_sum, hsum, map_zero]
  have hnorm := norm_sum_eq_sup'_of_pairwise_ne (s := u) (f := w) ⟨j,hju⟩ (by
    intro x hx y hy hxy
    rcases (hi.ne hxy).lt_or_gt with h' | h'
    · exact I.sep ht ht' (a x).2 (a y).2 (hu hx) (hv x).1 h' (hv y).2
    · exact (I.sep ht ht' (a y).2 (a x).2 (hu hy) (hv y).1 h' (hv x).2).symm)
  rw [he, norm_zero] at hnorm
  have : 0 < ‖w j‖ := by
    rw [norm_mul]
    exact mul_pos (norm_pos_iff.mpr (hu hju)) (ht.trans_le (hv j).1)
  exact this.not_ge ((Finset.le_sup' (fun i ↦ ‖w i‖) hju).trans hnorm.symm.le)

lemma parameter {t : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (L : IntermediateField k⟮t⟯ K) [FiniteDimensional k⟮t⟯ L] :
    ∃ u ∈ L, 0 < ‖u‖ ∧ ‖u‖ < 1 ∧ ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ‖u‖ := by
  let s : Set ℝ := Set.Ico ‖t‖ 1 ∩ Set.range (fun x : L ↦ ‖(x : K)‖)
  have htL : t ∈ L :=
    L.algebraMap_mem ⟨_, mem_adjoin_simple_self k t⟩
  have hs : s.Nonempty := ⟨_, ⟨le_rfl,ht'⟩, ⟨t,htL⟩, rfl⟩
  choose v hv using fun i : s ↦ i.2.2
  change ∀ i, ‖(v i : K)‖ = i.1 at hv
  have hfin : s.Finite := I.finite ht ht' L v
    (fun i ↦ by rw [hv]; exact i.2.1)
    (by simp only [hv]; exact Subtype.val_injective)
  obtain ⟨_,⟨⟨hle,hlt⟩,u,rfl⟩,hmax⟩ := Set.Finite.exists_maximalFor id s hfin hs
  refine ⟨u,u.2,ht.trans_le hle,hlt,fun x hx h ↦ ?_⟩
  rcases le_total ‖x‖ ‖t‖ with h' | h'
  · exact h'.trans hle
  · apply le_of_not_gt
    intro h''
    apply h''.not_ge
    exact hmax (j := ‖x‖) ⟨⟨h',h⟩, ⟨x,hx⟩, rfl⟩ h''.le

omit [IsUltrametricDist K] in
lemma digits {L : IntermediateField k K} {u : K} (uL : u ∈ L) (hu : 0 < ‖u‖)
    (hu' : ‖u‖ < 1) (hL : ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ‖u‖)
    {x : K} (xL : x ∈ L) (hx : ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : k[X], ‖x - aeval u f‖ < ε := by
  suffices ∀ n : ℕ, ∃ f : k[X], ‖x - aeval u f‖ ≤ ‖u‖ ^ n by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hu'
    obtain ⟨f,hf⟩ := this n
    exact ⟨f,hf.trans_lt hn⟩
  intro n
  induction n generalizing x with
  | zero => exact ⟨0, by simpa⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := I.residue hx
    have hmem := sub_mem xL (L.algebraMap_mem a)
    obtain ⟨f,hf⟩ := ih (div_mem hmem uL) (by
      rw [norm_div, div_le_one hu]
      exact hL _ hmem ha)
    refine ⟨C a + f * X, ?_⟩
    rw [map_add, map_mul, aeval_C, aeval_X, ← sub_sub,
      ← div_mul_cancel₀ (x - _) (norm_pos_iff.mp hu), ← sub_mul, norm_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right hf hu.le

end Ink

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring
