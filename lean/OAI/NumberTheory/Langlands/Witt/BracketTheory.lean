module

public import OAI.NumberTheory.Langlands.Witt.Bracket
import OAI.NumberTheory.Langlands.TeichMul
import OAI.NumberTheory.Langlands.WittVector.Unit
import OAI.NumberTheory.Langlands.Witt.Laurent.Fil
import OAI.ArithmeticGeometry.Langlands.DeepComplete
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Bracket ideal refinements
-/

namespace OAI.NumberTheory.Langlands.Witt

open ArithmeticGeometry.Langlands Langlands

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

local notation "L" => Laurent p (unitBall R)
local notation "J" => Laurent.bracket p R
local notation "A" => WittVector p (unitBall R)

public section

omit [NormPowClass R] [CharP R p] [PerfectRing R p] in
lemma coeff_deep_congr (x y : A) (s : ℝ) :
    (∀ i, Deep p (x.coeff i - y.coeff i) s) ↔
      ∀ i, Deep p ((x - y).coeff i) s := by
  let I : Ideal (unitBall R) := {
    carrier := {x | Deep p x s}
    zero_mem' := deep_zero
    add_mem' := Deep.add
    smul_mem' := fun a _ => (deep_zero_iff.mpr (unitBall.norm_le_one a)).mul_of_zero_left }
  let q := WittVector.map (p := p) (Ideal.Quotient.mk I)
  have h (x y : A) : (∀ i, Deep p (x.coeff i - y.coeff i) s) ↔ q x = q y := by
    change (∀ i, _ ∈ I) ↔ _
    rw [WittVector.ext_iff]
    simp_rw [q, WittVector.map_coeff, Ideal.Quotient.eq]
  rw [h, ← sub_eq_zero, ← map_sub, ← map_zero q, ← h]
  simp

lemma coeff_deep_of_bracket {x : A} {s : ℝ} (h : x ∈ bracket p R s) (i : ℕ) :
    Deep p (x.coeff i) s := by
  have hp : p^i ≠ 0 := pow_ne_zero i (Fact.out : p.Prime).ne_zero
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [← WittVector.digit_pow, hn, pow_succ]
  exact (deep_zero_iff.mpr (unitBall.norm_le_one _)).mul_of_zero_left (mem_bracket.mp h i)

omit [CharP R p] in
lemma digit_deep_iff_coeff (x : A) (i : ℕ) (s : ℝ) :
    Deep p (x.digit i) s ↔ Deep p (x.coeff i) (s * ((p^i : ℕ) : ℝ)) := by
  rw [Deep, Deep, ← WittVector.digit_pow, norm_pow_eq,
    pRad, pRad, ← neg_mul, Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (pRad_nonneg _ _)
    (pow_ne_zero i (Fact.out : p.Prime).ne_zero)).symm

lemma bracket_complete [CompleteSpace R] (x : ℝ → A)
    (hx : ∀ {s t}, s ≤ t → x t - x s ∈ bracket p R s) :
    ∃ y, ∀ s, y - x s ∈ bracket p R s := by
  choose c hc using fun i => complete_deep (p := p) (fun s => (x s).coeff i)
    (fun h => (coeff_deep_congr ..).mpr (coeff_deep_of_bracket (hx h)) i)
  let y := WittVector.mk p c
  refine ⟨y, fun s => mem_bracket.mpr fun i => (digit_deep_iff_coeff ..).mpr ?_⟩
  let d := s * ((p^i : ℕ) : ℝ)
  let t := max s d
  have h : Deep p ((x t - x s).coeff i) d :=
    (digit_deep_iff_coeff ..).mp (mem_bracket.mp (hx (le_max_left s d)) i)
  have hy : ∀ j, Deep p (((y - x s) - (x t - x s)).coeff j) d := by
    rw [sub_sub_sub_cancel_right, ← coeff_deep_congr]
    exact fun j => (hc j t).mono (le_max_right _ _)
  have := ((coeff_deep_congr ..).mpr hy i).add h
  rwa [sub_add_cancel] at this

namespace Laurent

private lemma exists_mod (x : L) (s : ℝ) (n : ℤ) :
    (∃ y : A, x - pz p (unitBall R) n * of y ∈ J s) ↔
      ∀ i < n, Deep p (x.digit i) s := by
  constructor
  · rintro ⟨y,hy⟩ i hi
    let a := pz p (unitBall R) n * of y
    have : ((x - a) - x).Fil n := by
      rw [sub_right_comm, sub_self, zero_sub]
      exact (fil_iff.mpr ⟨y,rfl⟩).neg
    rw [← fil_sub_iff.mp this i hi]
    exact Laurent.mem_bracket.mp hy i
  · intro h
    obtain ⟨b,hb⟩ := x.eventually_digit_zero
    obtain ⟨z,hz⟩ := Laurent.exists_digit (p := p)
      (fun i => if i < n then x.digit i else 0)
      ⟨b, fun i hi => by simp [hb i hi]⟩
    have : (x - z).Fil n := fil_sub_iff.mpr fun i hi => by rw [hz, ite_eq_left hi]
    obtain ⟨y,hy⟩ := fil_iff.mp this
    refine ⟨y, ?_⟩
    rw [hy, sub_sub_cancel, Laurent.mem_bracket]
    intro i; rw [hz]; split
    · exact h i ‹_›
    · exact deep_zero

lemma exists_integral_mod (s : ℝ) (x : L) :
    (∃ y : A, x - of y ∈ J s) ↔ ∀ i < 0, Deep p (x.digit i) s := by
  simpa using exists_mod x s 0

end Laurent

lemma exists_sub_pow_mem_bracket (s : ℝ) (x : A) (n : ℕ) :
    (∃ y : A, x - p^n * y ∈ bracket p R s) ↔
      ∀ i < n, Deep p (x.digit i) s := by
  simp_rw [← of_mem_bracket, map_sub, map_mul, map_pow, map_natCast, ← Laurent.pz_natCast]
  rw [Laurent.exists_mod]
  constructor
  · intro h i hi; simpa using h i (by exact_mod_cast hi)
  · intro h i hi
    rcases lt_or_ge i 0 with h' | h'
    · rw [Laurent.digit_of_neg _ h']; exact deep_zero
    · rw [← Int.toNat_of_nonneg h', Laurent.digit_of_nat]
      exact h _ (by omega)

lemma mem_bracket_iff_dvd_of_scaled {s : ℝ} (t : unitBall R) (ht : Depth p t s)
    (h : ∃ u : R, t.val * u = 1 ∧ Depth p u (-s)) (x : A) :
    x ∈ bracket p R s ↔ WittVector.teichmuller p t ∣ x := by
  constructor
  · intro hx
    obtain ⟨u,hu,hu'⟩ := h
    have hd (i) : Deep p (u * (x.digit i).val) 0 := by
      simpa using hu'.deep.mul (show Deep p (x.digit i).val s from mem_bracket.mp hx i)
    obtain ⟨y,hy⟩ := WittVector.exists_digit (p := p)
      (fun i => (⟨_, deep_zero_iff.mp (hd i)⟩ : unitBall R))
    refine ⟨y, WittVector.ext_digit fun i => ?_⟩
    rw [WittVector.digit_teichmuller_mul, hy]
    refine Subtype.ext ?_
    change _ = t.val * (u * _)
    rw [← mul_assoc, hu, one_mul]
  · rintro ⟨y,rfl⟩
    exact Ideal.mul_mem_right _ _ (teichmuller_mem_bracket.mpr ht.deep)

lemma bracket_le_jacobson [CompleteSpace R] {s : ℝ} (hs : 0 < s) :
    bracket p R s ≤ Ideal.jacobson ⊥ := by
  intro x hx
  apply Ideal.mem_jacobson_bot.mpr
  intro y
  rw [WittVector.isUnit_iff_coeff_zero, add_comm]
  change IsUnit (WittVector.constantCoeff (1 + x*y))
  rw [map_add, map_one, ← sub_neg_eq_add]
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_neg]
  exact (coeff_deep_of_bracket (Ideal.mul_mem_right y (bracket p R s) hx) 0).norm_le.trans_lt
    (by rw [← pRad_zero p]; exact pRad_lt_pRad.mpr hs)

end
end OAI.NumberTheory.Langlands.Witt
