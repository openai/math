module
public import OAI.NumberTheory.RankCircuits.XL.Auto.Flag
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology

/-! ## Matrix arguments indexing branches -/

variable {q : Primes}

/-- Two matrices carry the canonical line to the same line. -/
def Agree (x y : Gq q) : Prop := (x⁻¹ * y).c = 0

lemma agree_iff {x y : Gq q} : Agree x y ↔ x.a * y.c = x.c * y.a := by
  have h : (x⁻¹ * y).c = ((x.det⁻¹ : ℚ_[q]ˣ) : ℚ_[q]) * (x.a * y.c - x.c * y.a) := by
    rw [mul_c, inv_c, inv_d]; ring
  rw [Agree, h, mul_eq_zero, or_iff_right (Units.ne_zero _), sub_eq_zero]

@[refl]
lemma Agree.refl (x : Gq q) : Agree x x := by simp [Agree]

@[symm]
lemma Agree.symm {x y : Gq q} (h : Agree x y) : Agree y x := by
  rw [agree_iff] at *
  rw [mul_comm, ← h, mul_comm]

lemma kin_chart (x : Gq q) : ∃ (k : Kq q), Agree (kin q k) x ∧
    (∃ t, k = lower t ∨ k = turn * lower t) := by
  by_cases h : ‖x.c‖ ≤ ‖x.a‖
  · let t : ℤ_[q] := ⟨x.c / x.a, by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩
    refine ⟨lower t, agree_iff.mpr ?_, t, Or.inl rfl⟩
    by_cases z : x.a = 0
    · simpa [z] using h
    simp [t, z]
  · have hc := lt_of_not_ge h
    have z := norm_pos_iff.mp ((norm_nonneg _).trans_lt hc)
    let t : ℤ_[q] := ⟨-(x.a / x.c), by rw [norm_neg, norm_div]; exact div_le_one_of_le₀ hc.le (norm_nonneg _)⟩
    refine ⟨turn * lower t, agree_iff.mpr ?_, t, Or.inr rfl⟩
    simp [t, z]

lemma kin_cover (x : Gq q) :
    ∃ (k : Kq q), k.det = 1 ∧ ((kin q k)⁻¹ * x).c = 0 := by
  obtain ⟨k, e, t, h⟩ := kin_chart x
  exact ⟨k, by rcases h with rfl|rfl <;> simp, e⟩

lemma agree_kin {k h : Kq q} :
    Agree (kin q k) (kin q h) ↔ (k⁻¹ * h).c = 0 := by
  rw [Agree, ← map_inv, ← map_mul, kin_c]
  exact PadicInt.coe_eq_zero

lemma agree_flag {k h : Kq q} (e : Agree (kin q k) (kin q h)) (n : ℕ) :
    k⁻¹ * h ∈ flag q n := by rw [mem_flag, agree_kin.mp e, map_zero]

/-- A cocycle on lines is detected by standard-axis pairs in
integral unimodular frames. -/
lemma edge_detect {A : Type*} [AddCommGroup A] (D : Gq q → Gq q → A)
    (chain : ∀ x y z, D x y + D y z = D x z)
    (line : ∀ x y, Agree x y → D x y = 0)
    (test : ∀ k : Kq q, k.det = 1 → D (kin q k) (kin q k * turn) = 0)
    (x y : Gq q) :
    D x y = 0 := by
  let S := fun z => D z (1 : Gq q)
  have same (x y) (h : Agree x y) : S x = S y :=
    (chain _ _ _).symm.trans (by rw [line x y h, zero_add])
  have rot (k : Kq q) (h : k.det = 1) : S (kin q k) = S (kin q k * turn) :=
    (chain _ _ _).symm.trans (by rw [test k h, zero_add])
  have turn1 : S (turn : Gq q) = S 1 := by simpa using (rot 1 (map_one _)).symm
  have all_zero (x) : S x = S 1 := by
    obtain ⟨k, e, t, r⟩ := kin_chart x
    refine (same _ _ e).symm.trans ((rot k (by rcases r with rfl|rfl <;> simp)).trans ?_)
    rcases r with rfl|rfl
    · exact (same _ _ (by rw [agree_iff]; simp)).trans turn1
    · exact same _ _ (by rw [agree_iff]; simp)
  exact (add_eq_right.mp ((chain x y 1).trans ((all_zero _).trans (all_zero _).symm)))
