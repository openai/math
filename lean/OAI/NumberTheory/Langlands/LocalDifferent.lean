module

public import OAI.NumberTheory.Langlands.IndexTower
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Trace.Basic
import OAI.NumberTheory.Langlands.LocalNorm
import OAI.NumberTheory.Langlands.PadicLocalField

/-!
# Local different via optimal trace loss

Instead of starting with the different ideal or a monogenic basis,
we define the different exponent via the best possible trace bound.
This lets us prove tower, trace-duality, and rough bounds at once.
In particular `trace_dual_iff` identifies this exponent with the
classical one.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

omit [LocalFld K] [IsUltrametricDist K] [LocalFld L] [IsUltrametricDist L]
  [NormSMulClass K L] in
private lemma ne_zero_of_trace_ne {x : L} (hx : Algebra.trace K L x ≠ 0) : x ≠ 0 :=
  fun h ↦ hx (by rw [h, map_zero])

private lemma loss_nonneg {x : L} (hx : Algebra.trace K L x = 1) :
    0 ≤ -ordInt x := by
  have h := norm_trace_le K x
  rw [hx, norm_one] at h
  rw [neg_nonneg, ← WithTop.coe_le_coe, WithTop.coe_zero,
    coe_ordInt (ne_zero_of_trace_ne K L (hx ▸ one_ne_zero)), ← not_lt, ord_pos]
  exact not_lt.mpr h

private lemma loss_exists :
    ∃ n : ℕ, ∃ x : L, Algebra.trace K L x = 1 ∧ -ordInt x = n := by
  have := LocalFld.finiteDimensional K L
  obtain ⟨x, hx⟩ := Algebra.trace_surjective K L 1
  exact ⟨_, x, hx, (Int.toNat_of_nonneg (loss_nonneg K L hx)).symm⟩

namespace Optimal

private def traceLoss : ℕ :=
  open Classical in Nat.find (loss_exists K L)

private lemma exists_trace_one :
    ∃ x : L, Algebra.trace K L x = 1 ∧ ordInt x = -(traceLoss K L : ℤ) := by
  classical
  obtain ⟨x, hx, hx'⟩ := Nat.find_spec (loss_exists K L)
  exact ⟨x, hx, neg_eq_iff_eq_neg.mp hx'⟩

private lemma traceLoss_le {x : L} (hx : Algebra.trace K L x = 1) :
    (traceLoss K L : ℤ) ≤ -ordInt x := by
  classical
  rw [← Int.toNat_of_nonneg (loss_nonneg K L hx)]
  exact_mod_cast Nat.find_min' (loss_exists K L)
    (show ∃ x' : L, Algebra.trace K L x' = 1 ∧ -ordInt x' = (-ordInt x).toNat from
      ⟨x, hx, (Int.toNat_of_nonneg (loss_nonneg K L hx)).symm⟩)

private lemma exists_trace_eq (a : K) (ha : a ≠ 0) :
    ∃ x : L, Algebra.trace K L x = a ∧
      ordInt x = ramIndex K L * ordInt a - traceLoss K L := by
  obtain ⟨y, h, hy⟩ := exists_trace_one K L
  have hy0 : y ≠ 0 := ne_zero_of_trace_ne K L (by rw [h]; exact one_ne_zero)
  refine ⟨a • y, by simp [h], ?_⟩
  rw [ordInt_smul K L ha hy0, hy, sub_eq_add_neg]

private lemma ordInt_le_trace {x : L} (h : Algebra.trace K L x ≠ 0) :
    ordInt x ≤ ramIndex K L * ordInt (Algebra.trace K L x) - traceLoss K L := by
  have t : Algebra.trace K L ((Algebra.trace K L x)⁻¹ • x) = 1 := by
    simp [h]
  have e := traceLoss_le K L t
  rw [ordInt_smul K L (inv_ne_zero h) (ne_zero_of_trace_ne K L h), ordInt_inv,
    mul_neg] at e
  omega

section
variable (M : Type) [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
    [Algebra K M] [NormSMulClass K M] [Algebra L M] [NormSMulClass L M]
    [IsScalarTower K L M]

private lemma traceLoss_tower :
    traceLoss K M = traceLoss L M + ramIndex L M * traceLoss K L := by
  have := LocalFld.finiteDimensional K L
  have := LocalFld.finiteDimensional L M
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, Nat.cast_mul]
  apply le_antisymm
  · obtain ⟨x, hx, hx'⟩ := exists_trace_one K L
    obtain ⟨y, hy, hy'⟩ := exists_trace_eq L M x
      (ne_zero_of_trace_ne K L (hx ▸ one_ne_zero))
    have h : Algebra.trace K M y = 1 := by
      rw [← Algebra.trace_trace (S := L), hy, hx]
    have := traceLoss_le K M h
    rw [hy', hx', mul_neg] at this
    omega
  · obtain ⟨y, hy, hy'⟩ := exists_trace_one K M
    rw [← Algebra.trace_trace (S := L)] at hy
    have h := ordInt_le_trace L M (ne_zero_of_trace_ne K L (hy ▸ one_ne_zero))
    rw [hy'] at h
    have hm := mul_le_mul_of_nonneg_left (traceLoss_le K L hy)
      (Int.natCast_nonneg (ramIndex L M))
    rw [mul_neg] at hm
    omega

end

private def absLoss :=
  letI := resAlgebra K
  traceLoss ℚ_[(resChar K).val] K

private lemma absLoss_eq (p : ℕ) [Fact p.Prime] [A : Algebra ℚ_[p] K]
    [NormSMulClass ℚ_[p] K] :
    absLoss K = traceLoss ℚ_[p] K := by
  have : (resChar K).val = p := by rw [resChar_extension ℚ_[p] K, resChar_padic]
  subst p
  have e : A = (resAlgebra K).toAlgebra := Algebra.algebra_ext _ _ <|
    DFunLike.congr_fun (algebraMap_padic _ K (norm_resChar K))
  subst A
  rfl

end Optimal

/-- Wild part of different exponent, or optimal valuation loss
necessary for lifting a given element through trace. Independent
of the embedding, so defined without it. -/
def traceLoss : ℕ :=
  Optimal.absLoss L - ramIndex K L * Optimal.absLoss K

/-- Local different exponent. -/
@[expose] def diffExp : ℕ := traceLoss K L + (ramIndex K L - 1)

lemma diffExp_add_one : diffExp K L + 1 = traceLoss K L + ramIndex K L := by
  have := ramIndex_pos K L
  unfold diffExp
  omega

private lemma traceLoss_eq : traceLoss K L = Optimal.traceLoss K L := by
  let p := (resChar K).val
  let : NormedAlgebra ℚ_[p] K := resAlgebra K
  let := compNormedAlgebra ℚ_[p] K L
  have : IsScalarTower ℚ_[p] K L := .of_algebraMap_eq fun _ ↦ rfl
  rw [traceLoss, Optimal.absLoss_eq L p, Optimal.absLoss_eq K p,
    Optimal.traceLoss_tower ℚ_[p] K L, Nat.add_sub_cancel]

lemma exists_trace_one :
    ∃ x : L, Algebra.trace K L x = 1 ∧ ordInt x = -(traceLoss K L : ℤ) := by
  rw [traceLoss_eq]; exact Optimal.exists_trace_one K L

lemma traceLoss_le {x : L} (hx : Algebra.trace K L x = 1) :
    (traceLoss K L : ℤ) ≤ -ordInt x := by
  rw [traceLoss_eq]; exact Optimal.traceLoss_le K L hx

lemma exists_trace_eq (a : K) (ha : a ≠ 0) :
    ∃ x : L, Algebra.trace K L x = a ∧
      ordInt x = ramIndex K L * ordInt a - traceLoss K L := by
  rw [traceLoss_eq]; exact Optimal.exists_trace_eq K L a ha

lemma ordInt_le_trace {x : L} (h : Algebra.trace K L x ≠ 0) :
    ordInt x ≤ ramIndex K L * ordInt (Algebra.trace K L x) - traceLoss K L := by
  rw [traceLoss_eq]; exact Optimal.ordInt_le_trace K L h

/-- Trace descends fractional powers with the different shift. -/
lemma le_ord_trace {x : L} {z : ℤ}
    (hx : ((ramIndex K L * z - diffExp K L : ℤ) : WithTop ℤ) ≤ ord L x) :
    (z : WithTop ℤ) ≤ ord K (Algebra.trace K L x) := by
  by_cases h : Algebra.trace K L x = 0
  · rw [h, (ord K).map_zero]
    exact le_top
  rw [← coe_ordInt h, WithTop.coe_le_coe]
  rw [← coe_ordInt (ne_zero_of_trace_ne K L h), WithTop.coe_le_coe] at hx
  by_contra! hlt
  have h' : ordInt (Algebra.trace K L x) + 1 ≤ z := by omega
  have hm := mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg (ramIndex K L))
  rw [mul_add, mul_one] at hm
  have := diffExp_add_one K L
  have := ordInt_le_trace K L h
  omega

/-- Sharpness, even prescribing which element of valuation `z-1`
to hit by trace pairing. -/
lemma exists_trace_mul {x : L} {z : ℤ}
    (hx : ord L x < ((ramIndex K L * z - diffExp K L : ℤ) : WithTop ℤ))
    (a : K) (ha : ((z - 1 : ℤ) : WithTop ℤ) ≤ ord K a) :
    ∃ y ∈ integers L, Algebra.trace K L (x * y) = a := by
  have hx0 : x ≠ 0 := by
    intro e
    rw [e, (ord L).map_zero] at hx
    exact not_lt_of_ge le_top hx
  obtain rfl | ha0 := eq_or_ne a 0
  · exact ⟨0, zero_mem _, by simp⟩
  rw [← coe_ordInt hx0, WithTop.coe_lt_coe] at hx
  rw [← coe_ordInt ha0, WithTop.coe_le_coe] at ha
  obtain ⟨b, hb, hb'⟩ := exists_trace_eq K L a ha0
  refine ⟨b / x, ?_, by rwa [mul_div_cancel₀ _ hx0]⟩
  have hb0 : b ≠ 0 := ne_zero_of_trace_ne K L (hb ▸ ha0)
  rw [mem_integers, ← ordInt_nonneg, ordInt_div hb0 hx0, hb']
  have h := mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg (ramIndex K L))
  rw [mul_sub, mul_one] at h
  have := diffExp_add_one K L
  omega

lemma trace_level_iff (x : L) (z : ℤ) :
    (∀ y ∈ integers L, (z : WithTop ℤ) ≤ ord K (Algebra.trace K L (x * y))) ↔
      ((ramIndex K L * z - diffExp K L : ℤ) : WithTop ℤ) ≤ ord L x := by
  constructor
  · intro h
    by_contra! hx
    have ha := (isUnif_uniformizer K).ord_zpow (z - 1)
    obtain ⟨y, hy, e⟩ := exists_trace_mul K L hx _ ha.ge
    have := h y hy
    rw [e, ha, WithTop.coe_le_coe] at this
    omega
  · intro hx y hy
    apply le_ord_trace
    rw [AddValuation.map_mul]
    exact hx.trans (le_add_of_nonneg_right (mem_integers_iff.mp hy))

/-- The trace dual is exactly the fractional ideal with exponent `-diffExp K L`. -/
theorem trace_dual_iff (x : L) :
    (∀ y ∈ integers L, Algebra.trace K L (x * y) ∈ integers K) ↔
      ((-(diffExp K L : ℤ) : ℤ) : WithTop ℤ) ≤ ord L x := by
  simpa only [mem_integers_iff, WithTop.coe_zero, mul_zero, zero_sub]
    using trace_level_iff K L x 0

lemma traceLoss_le_finrank :
    (traceLoss K L : ℤ) ≤ ordInt (Module.finrank K L : L) := by
  have := LocalFld.finiteDimensional K L
  have h : (Module.finrank K L : K) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  have t : Algebra.trace K L ((Module.finrank K L : L)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap K L), ← map_inv₀, Algebra.trace_algebraMap]
    simp [h]
  simpa only [ordInt_inv, neg_neg] using traceLoss_le K L t

variable (M : Type) [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
    [Algebra L M] [NormSMulClass L M]

lemma traceLoss_tower :
    traceLoss K M = traceLoss L M + ramIndex L M * traceLoss K L := by
  let := compNormedAlgebra K L M
  have : IsScalarTower K L M := .of_algebraMap_eq fun _ ↦ rfl
  rw [traceLoss_eq, traceLoss_eq, traceLoss_eq, Optimal.traceLoss_tower K L M]

theorem diffExp_tower :
    diffExp K M = diffExp L M + ramIndex L M * diffExp K L := by
  have h := congrArg (ramIndex L M * ·) (diffExp_add_one K L)
  rw [mul_add, mul_one, mul_add, mul_comm _ (ramIndex K L), ramIndex_mul] at h
  have := diffExp_add_one L M
  let := compNormedAlgebra K L M
  have := diffExp_add_one K M
  have := traceLoss_tower K L M
  omega

end OAI.NumberTheory.Langlands
