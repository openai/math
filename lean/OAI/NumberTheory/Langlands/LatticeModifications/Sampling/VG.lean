module

public import OAI.NumberTheory.Langlands.LatticeModifications.Booklet
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Value-group depths -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.VG
open Filter Topology

variable {K : Type*} [NontriviallyNormedField K] {x y : ℝ}

lemma zero (K : Type*) [NontriviallyNormedField K] : VG K 0 := ⟨1,by simp⟩

lemma neg : VG K x → VG K (-x)
  | ⟨a,e⟩ => ⟨a⁻¹, by rw [norm_inv,e,Real.exp_neg (-(x))]⟩

lemma add : VG K x → VG K y → VG K (x+y)
  | ⟨a,e⟩, ⟨b,f⟩ => ⟨a*b, by rw [norm_mul,e,f,neg_add,Real.exp_add]⟩

lemma sub (h : VG K x) (g : VG K y) : VG K (x-y) := add h (neg g)

lemma int (n : ℤ) : VG K x → VG K (n * x)
  | ⟨a,e⟩ => ⟨a ^ n, by
      rw [norm_zpow,e, ← mul_neg]
      exact_mod_cast (Complex.exp_int_mul (-x) n).symm⟩

variable [IsAlgClosed K]

lemma rat (q : ℚ) (h : VG K x) : VG K (q * x) := by
  obtain ⟨a,e⟩ := int q.num h
  obtain ⟨b,p⟩ := IsAlgClosed.exists_pow_nat_eq a q.den_pos
  refine ⟨b,pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le q.den_ne_zero |>.mp ?_⟩
  rw [← norm_pow,p,e, ← Real.exp_nat_mul,mul_neg,← mul_assoc]
  rw [show (q.den : ℝ) * q = q.num by rw [Rat.cast_def]; field_simp]

lemma div (q : ℚ) (h : VG K x) : VG K (x / q) := by simpa [div_eq_inv_mul] using h.rat q⁻¹

variable (K)

lemma between (h : x < y) : ∃ z, VG K z ∧ x < z ∧ z < y := by
  obtain ⟨a,r⟩ := NormedField.exists_lt_norm K 1
  let t := Real.log ‖a‖
  have v : VG K t :=
    neg_neg t ▸ neg (show VG K (-t) from ⟨a, by rw [neg_neg, Real.exp_log (one_pos.trans r)]⟩)
  have p : 0 < t := Real.log_pos r
  obtain ⟨q,l,u⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right p).mpr h)
  exact ⟨_,rat q v,(div_lt_iff₀ p).mp l,(lt_div_iff₀ p).mp u⟩

lemma dense : Dense {x | VG K x} := dense_of_exists_between (by
  intro x y h
  obtain ⟨z,e,l⟩ := between K h
  exact ⟨z,e,l⟩)

lemma pi_dense (ι : Type*) : Dense {x : ι → ℝ | ∀ i, VG K (x i)} := by
  refine (dense_pi (Set.univ : Set ι) (fun _ _ => dense K)).mono ?_
  exact fun _ h i => h i trivial

lemma frequently : ∃ᶠ s in 𝓝[>] (0 : ℝ), VG K s := by
  rw [frequently_iff]
  intro S h
  obtain ⟨a,p,m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨s,e,l⟩ := between K p
  exact ⟨s,m l,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.VG
