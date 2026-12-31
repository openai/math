module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Height
import Mathlib.LinearAlgebra.Vandermonde

/-! Interpolation with exponential height budget -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate
open Function

section
variable {K : Type} [Field K] {r : ℕ}

theorem vdm {a c : Fin r → K} {z : Fin r → K} (hz : Injective z)
    (h : ∀ i, ∑ t, a t * z i ^ t.val = ∑ t, c t * z i ^ t.val) : a = c := by
  rw [← sub_eq_zero]
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hz
  intro i
  simp [sub_mul, Finset.sum_sub_distrib, h]

/-- Interpolation by consecutive powers, by the recurrence with nodes `z`.
Increase the interval of supported integer powers by one on both sides in each
step; thus even exponential costs are acceptable here. -/
theorem affordable {z : Fin r → K} {d : ℕ} (nz : ∀ i, z i ≠ 0)
    (up : ∀ i, Small d 1 (z i)) (dn : ∀ i, Small d 1 (z i)⁻¹)
    (k : ℕ) (j : ℤ) (hj : -k ≤ j) (hj' : j < (r : ℤ) + k) :
    ∃ a : Fin r → K, (∀ t, Small (d ^ (r * k)) (2 ^ (r * k)) (a t)) ∧
      ∀ i, ∑ t, a t * z i ^ t.val = z i ^ j := by
  classical
  induction k generalizing j with
  | zero =>
    obtain ⟨t, rfl⟩ : ∃ t : Fin r, j = t.val := ⟨⟨j.toNat, by omega⟩, by simp; omega⟩
    refine ⟨fun i ↦ if t = i then 1 else 0, fun i ↦ ?_, by simp⟩
    simp only [mul_zero, pow_zero]
    split
    · exact Small.one
    · exact Small.zero zero_le_one
  | succ k ih =>
    by_cases mid : -k ≤ j ∧ j < (r : ℤ) + k
    · obtain ⟨a, h, e⟩ := ih j mid.1 mid.2
      have le := Nat.mul_le_mul_left r (Nat.le_succ k)
      exact ⟨a, fun i ↦ (h i).mono (pow_dvd_pow _ le)
        (pow_le_pow_right₀ (by norm_num) le), e⟩
    let b : ℤ := if j < -k then 1 else -1
    let T := (Finset.univ : Finset (Fin r)).powerset.erase ∅
    let C (s : Finset (Fin r)) := -(∏ i ∈ s, -(z i ^ b)⁻¹)
    let e (s : Finset (Fin r)) := j + b * s.card
    have eq (i) : ∑ s ∈ T, C s * z i ^ e s = z i ^ j := by
      let f (l) := -(z l ^ b)⁻¹ * z i ^ b
      have root : ∏ l, (1 + f l) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, zpow_ne_zero b (nz i)])
      rw [Finset.prod_one_add, ← Finset.sum_erase_add _ _ (by simp : ∅ ∈ _),
        Finset.prod_empty, ← eq_neg_iff_add_eq_zero] at root
      calc
        _ = ∑ s ∈ T, (∏ l ∈ s, f l) * -(z i ^ j) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [C, e, f, Finset.prod_mul_distrib, Finset.prod_const,
            zpow_add₀ (nz _), zpow_mul, zpow_natCast]
          ring
        _ = _ := by rw [← Finset.sum_mul, root]; ring
    have card (s : Finset (Fin r)) : s.card ≤ r := by simpa using s.card_le_univ
    have inward (s) (hs : s ∈ T) : -k ≤ e s ∧ e s < (r : ℤ) + k := by
      have := card s
      have : s.card ≠ 0 := Finset.card_ne_zero.mpr
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1)
      unfold e b; split <;> omega
    choose! a ha eqa using fun s hs ↦ ih _ (inward s hs).1 (inward s hs).2
    refine ⟨fun t ↦ ∑ s ∈ T, C s * a s t, fun t ↦ ?_, fun i ↦ ?_⟩
    · have hc (s) : Small (d ^ r) 1 (C s) := by
        have term (i) : Small d 1 (z i ^ b)⁻¹ := by
          unfold b; split
          · simpa using dn i
          · simpa using up i
        exact (Small.prod (fun i _ ↦ (term i).neg)).neg.mono (pow_dvd_pow _ (card s)) (by simp)
      refine (Small.sum fun s hs ↦ (hc s).mul (ha s hs t)).mono ?_ ?_
      · rw [Nat.mul_succ, pow_add, mul_comm]
      · rw [Nat.mul_succ, pow_add, mul_comm _ (2 ^ r : ℝ), one_mul]
        gcongr
        exact_mod_cast (show T.card ≤ 2 ^ r by
          have : T.card ≤ Finset.univ.powerset.card (α := Finset (Fin r)) :=
            Finset.card_le_card (Finset.erase_subset ..)
          simpa using this)
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm, ← eq]
      exact Finset.sum_congr rfl fun s hs ↦ by
        rw [← eqa s hs i, Finset.mul_sum]; simp_rw [mul_assoc]

end

@[expose] def sign : Ori → ℤ
  | .low => -1
  | .high => 1

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

variable (m : Model ℓ)
variable (p : Nat.Primes)

open scoped Classical

@[expose] def nodes := (m.L p).toFinset
@[expose] def r := (m.nodes p).card
abbrev T := Fin (m.r p)
@[expose] def ν (i : m.T p) : A := ((m.nodes p).equivFin.symm i).val

lemma ν_injective : Injective (m.ν p) :=
  fun _ _ h ↦ (m.nodes p).equivFin.symm.injective (Subtype.ext h)

@[simp]
lemma range_ν {z} : z ∈ Set.range (m.ν p) ↔ z ∈ m.L p := by
  rw [Set.mem_range]
  unfold ν T r
  rw [← (m.nodes p).equivFin.exists_congr_right]
  simp only [Equiv.symm_apply_apply]
  simp [nodes]

lemma ν_mem (i) : m.ν p i ∈ m.L p := (m.range_ν p).mp ⟨i, rfl⟩

lemma r_le : m.r p ≤ m.n := (Multiset.toFinset_card_le _).trans_eq (m.notes p).card

lemma r_pos : 0 < m.r p := by
  obtain ⟨z, h⟩ := Multiset.card_pos_iff_exists_mem.mp ((m.notes p).card.symm ▸ m.pos)
  exact Finset.card_pos.mpr ⟨z, Multiset.mem_toFinset.mpr h⟩

lemma interp (b : Ori) (j : ℤ) (k : ℕ) (hk : j.natAbs ≤ k) :
    ∃ a : m.T p → A, (∀ t, Small (p.val ^ (m.w * (m.n * k))) (2 ^ (m.n * k)) (a t)) ∧
      ∀ z ∈ m.L p, ∑ t, a t * (z ^ sign b) ^ t.val = (z ^ sign b) ^ j := by
  let x (i) := m.ν p i ^ sign b
  have nz (i) : x i ≠ 0 := zpow_ne_zero _ (m.nz (m.ν_mem p i))
  have sm (i) : Small (p.val ^ m.w) 1 (x i) ∧ Small (p.val ^ m.w) 1 (x i)⁻¹ := by
    have h := m.small_up (m.ν_mem p i)
    have h' := m.small_down (m.ν_mem p i)
    cases b <;> simp [x, sign, h, h']
  have := m.r_pos p
  obtain ⟨a, s, h⟩ := affordable nz (fun i ↦ (sm i).1) (fun i ↦ (sm i).2)
    k j (by omega) (by omega)
  have all (z) (hz : z ∈ m.L p) :
      ∑ t, a t * (z ^ sign b) ^ t.val = (z ^ sign b) ^ j := by
    obtain ⟨i, rfl⟩ := (m.range_ν p).mpr hz
    exact h i
  have le := Nat.mul_le_mul_right k (m.r_le p)
  refine ⟨a, fun i ↦ ?_, all⟩
  rw [pow_mul]
  exact (s i).mono (pow_dvd_pow _ le) (pow_le_pow_right₀ (by norm_num) le)

/-! Descent to raw coefficient field. Normalized roots need not even
be invariant as a multiset. Pay for the raw coefficient in E. -/

@[expose] def lease (k : ℤ) (a : A) :=
  Function.invFun m.E.emb (a * m.b p ^ (-k))

/-- Right to transfer the normalized coefficient at pitch k. -/
@[expose] def Rent (k : ℤ) (a : A) : Prop :=
  m.E.emb (m.lease p k a) = a * m.b p ^ (-k)

lemma rent (k : ℤ) (a : A) (h : ∃ x, m.E.emb x = a * m.b p ^ (-k)) : m.Rent p k a :=
  Function.invFun_eq h

lemma rent_even (k : ℕ) (hk : Even k) (x : m.E) : m.Rent p k (m.E.emb x) := by
  apply rent
  obtain ⟨n, rfl⟩ := hk
  refine ⟨x * (((p.val : m.E) ^ m.w) ^ n)⁻¹, ?_⟩
  rw [← two_mul, zpow_neg, zpow_natCast, pow_mul, m.b_sq]
  simp

lemma Rent.raw_mul {m : Model ℓ} {p k a} (h : m.Rent p k a) (z : A) :
    m.E.emb (m.lease p k a) * (m.b p * z) ^ k = a * z ^ k := by
  rw [h, mul_zpow, zpow_neg, mul_assoc, inv_mul_cancel_left₀ (zpow_ne_zero _ (m.b_ne p))]

/-- Consecutive shift interpolation of a covariant observable pays rent. -/
lemma rents (b : Ori) (j : ℤ) (a : m.T p → A) (f : A → A)
    (hf : ∀ g : A →+* A, (∀ x, g (m.E.emb x) = m.E.emb x) → ∀ z, g (f z) = f (g z))
    (e : ∀ z ∈ m.L p,
      ∑ i, a i * z ^ (sign b * (j + i.val)) = f (m.b p * z))
    (t) : m.Rent p (sign b * (j + t.val)) (a t) := by
  let x (z : A) := z ^ sign b
  let c (i) := a i * m.b p ^ (-(sign b * (j + i.val)))
  have eq : ∀ z ∈ raw (m.b p) (m.L p),
      ∑ i, c i * x z ^ i.val = f z / x z ^ j := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hz
    have nz : x (m.b p * u) ≠ 0 := zpow_ne_zero _ (mul_ne_zero (m.b_ne p) (m.nz hu))
    apply (eq_div_iff (zpow_ne_zero _ nz)).mpr
    rw [Finset.sum_mul, ← e u hu]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ nz, add_comm _ j]
    unfold x
    rw [← zpow_mul, mul_zpow]
    unfold c
    rw [zpow_neg, mul_assoc,
      inv_mul_cancel_left₀ (zpow_ne_zero _ (m.b_ne p))]
  let r (i) := m.b p * m.ν p i
  have inj : Injective (fun i ↦ x (r i)) := by
    intro i k e
    apply m.ν_injective
    apply mul_left_cancel₀ (m.b_ne p)
    cases b <;> simpa [x, sign, r] using e
  apply rent
  apply lift_fixed
  intro g hg
  refine congr_fun (vdm (a := fun i ↦ g (c i)) (c := c) inj ?_) t
  intro i
  have mem : r i ∈ raw (m.b p) (m.L p) :=
    Multiset.mem_map.mpr ⟨_, m.ν_mem p i, rfl⟩
  rw [eq _ mem]
  rw [← (m.notes p).invariant g hg] at mem
  obtain ⟨z, hz, ez⟩ := Multiset.mem_map.mp mem
  simpa [x, ez, hf g hg] using congrArg g (eq z hz)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
