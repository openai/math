module

public import OAI.NumberTheory.Langlands.LocalChar.ZigzagBasic
public import OAI.NumberTheory.Langlands.Param.ArchGamma
public import OAI.NumberTheory.Langlands.LocalChar
import OAI.NumberTheory.Langlands.LocalChar.LocalCharArch

/-!
# Zigzag characterized by twisted gamma tests

We prove the archimedean combinatorial lemma:
* For two lists of characters of a local field K=ℝ or ℂ, suppose that the divisors of
  the products of their gamma factors after twist by any unitary character agree.
* Then they are related by a Zigzag (and hence their gamma products agree).

Write γ(χ) for the gamma factor, p(χ) for the holomorphic exponent. The idea is to separate
two invariants. Twisting by holomorphic power k, the ratio of gamma factors detects p; this
recovers the multiset of p's from the tests. The divisor of the tail, γ times Γℂ shifted by
p, is invariant under such twisting. A pole test detects characters in the orbit of 1 under
holomorphic powers; after twisting, this lets us match orbits across the two lists. A Zigzag
crossing re-pairs holomorphic exponents with tail invariants. After arbitrarily permuting,
a single crossing is enough to match one character exactly; then we peel it off.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open ArchGamma ArchBlock MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] (χ : LocalChar K)

/-- After multiplying the gamma factor by the complex gamma at the holomorphic shift.
The tail divisor is invariant under twisting by integral holomorphic powers. -/
def gammaTail : MerUnits := χ.toParam.archGamma * C χ.holo

private theorem gammaTail_real (hr : absDegree K = 1) (e : Fin 2) (p : ℂ) :
    (arch K e.val p).gammaTail =
      i ^ e.val * (R (-p + e.val)).reflect 1 * R (p + (1 - e.val)) := by
  have h : C p = R (p + e.val) * R (p + (1 - e.val)) := by
    fin_cases e <;> simp [C_eq, mul_comm]
  rw [gammaTail, toParam_real hr, Param.archGamma_real hr,
    holo_real hr, h, ← mul_assoc, GLine, div_mul_cancel]

private theorem gammaTail_complex (hc : absDegree K = 2) (m : ℤ) (t : ℂ) :
    (arch K m t).gammaTail = i ^ m * (C (-t + m / 2)).reflect 1 := by
  rw [gammaTail, toParam_complex hc, Param.archGamma_complex hc, GP, holo_complex hc,
    div_right_comm, div_mul_cancel, zpow_add, zpow_one, mul_right_comm, mul_div_cancel_right]

private theorem gammaTail_complex_step (hc : absDegree K = 2) (k : ℤ) :
    (χ * holPow K k).gammaTail = χ.gammaTail * i ^ k := by
  refine arch_cases χ ?_
  intro m t
  rw [holPow, ← arch_add, hc, gammaTail_complex hc, gammaTail_complex hc,
    zpow_add, mul_right_comm _ _ (i ^ k)]
  push_cast
  rw [show -(t + k/2) + (m+k)/2 = -t + m/2 by ring]

theorem gamma_mul_holPow (k : ℤ) :
    (χ * holPow K k).toParam.archGamma =
      χ.toParam.archGamma * (i ^ k * C χ.holo / C (χ.holo + k)) := by
  rcases absDegree_arch K with hr | hc
  · refine real_cases hr χ ?_
    intro f t
    obtain ⟨e, he⟩ : ∃ e : Fin 2, ((f.val : ℤ)+k)%2 = e.val :=
      ⟨⟨(((f.val : ℤ)+k)%2).toNat, by omega⟩, by dsimp; omega⟩
    have h : arch K f.val t * holPow K k = arch K e.val (t+k) := by
      rw [holPow, hr, ← arch_add, arch_ext_iff, weight_arch_fin]
      simp [weight_arch, hr, he]
    rw [h, toParam_real hr, toParam_real hr, holo_real hr,
      Param.archGamma_real hr, Param.archGamma_real hr]
    exact GLine_translate k e f t (by omega)
  · have h := gammaTail_complex_step χ hc k
    rw [gammaTail, gammaTail, holo_mul, holo_holPow] at h
    rw [← mul_div_assoc, eq_div_iff_mul_eq', h, mul_assoc, mul_comm _ (i ^ k)]

private theorem C_step (s : ℂ) :
    Gammaℂ.ord (s+1) - Gammaℂ.ord s = if s = 0 then 1 else 0 := by
  classical
  rw [ord_Gammaℂ, ord_Gammaℂ]
  by_cases hs : s = 0
  · subst s
    have hn : ¬ ∃ n : ℕ, (0 : ℂ) + 1 = -n := by
      rintro ⟨n, h⟩
      have := congrArg Complex.re h
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [ite_eq_right hn, ite_eq_left (show ∃ n : ℕ, (0 : ℂ) = -n from ⟨0, by simp⟩)]
    simp
  · have h : (∃ n : ℕ, s+1 = -n) ↔ ∃ n : ℕ, s = -n := by
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n+1, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, neg_add_rev, ← hn]
        ring
      · rintro ⟨(_|n), he⟩
        · exact False.elim (hs (by simpa using he))
        refine ⟨n, ?_⟩
        rw [he, Nat.cast_succ]; ring
    simp [h, hs]

theorem detect_holo (p : ℂ) :
    χ.toParam.archGamma.ord (-p) - (χ * holPow K 1).toParam.archGamma.ord (-p) =
      if p = χ.holo then 1 else 0 := by
  rw [gamma_mul_holPow, Int.cast_one, zpow_one, ord_mul, ord_div, ord_mul,
    i, ord_const, zero_add, C, C, ord_translate, ord_translate, ← add_assoc,
    sub_add_eq_sub_sub, sub_self, zero_sub, neg_sub, C_step]
  simp only [neg_add_eq_zero]

/-- A tail pole test nonnegative, positive for the trivial character and detecting
the orbit of holomorphic powers. -/
def tailTest : ℤ :=
  (if absDegree K = 1 then 0 else χ.gammaTail.ord 0) - χ.gammaTail.ord 1

private theorem test_complex (hc : absDegree K = 2) (m : ℤ) (t : ℂ) :
    (arch K m t).tailTest = if t = m / 2 then 1 else 0 := by
  simp [tailTest, hc, gammaTail_complex hc, i, C]
  rw [add_comm 1, C_step]
  simp only [neg_add_eq_zero]

private theorem test_real (hr : absDegree K = 1) (e : Fin 2) (t : ℂ) :
    (arch K e.val t).tailTest =
      0 - (Gammaℝ.ord (-t + e.val) + Gammaℝ.ord (1 + (t + (1 - e.val)))) := by
  simp [tailTest, hr, gammaTail_real hr, i, R]

theorem tailTest_nonneg : 0 ≤ χ.tailTest := by
  rcases absDegree_arch K with hr | hc
  · refine real_cases hr χ ?_
    intro e t
    rw [test_real hr, ord_Gammaℝ, ord_Gammaℝ]
    split_ifs <;> decide
  · refine arch_cases χ ?_
    intro m t
    rw [test_complex hc]
    split <;> decide

theorem tailTest_one_pos : 0 < (1 : LocalChar K).tailTest := by
  have h : arch K 0 0 = 1 := by simp [arch_zero]
  rw [← h]
  rcases absDegree_arch K with hr | hc
  · change 0 < (arch K (0 : Fin 2).val 0).tailTest
    rw [test_real hr]
    norm_num
    rw [ord_Gammaℝ, ord_Gammaℝ_of_re_pos (z := 2) (by norm_num), ite_eq_left]
    · decide
    · exact ⟨0, by simp⟩
  · simp [test_complex hc]

theorem exists_holPow_of_tailTest_pos : 0 < χ.tailTest → ∃ k, χ = holPow K k := by
  rcases absDegree_arch K with hr | hc
  · refine real_cases hr χ ?_
    intro e t h
    suffices ∃ k : ℤ, k % 2 = e.val ∧ t = k by
      obtain ⟨k, he, rfl⟩ := this
      refine ⟨k, ?_⟩
      rw [holPow, arch_ext_iff, weight_arch_fin]
      simp [weight_arch, hr, he]
    rw [test_real hr, ord_Gammaℝ, ord_Gammaℝ] at h
    split at h
    · next hn =>
        obtain ⟨n, hn⟩ := hn
        refine ⟨e.val + 2*n, by omega, ?_⟩
        push_cast
        rw [← neg_neg (2 * (n : ℂ)), ← hn]
        ring
    · split at h
      · next hn =>
          obtain ⟨n, hn⟩ := hn
          refine ⟨(e.val - 2) - 2*n, by omega, ?_⟩
          push_cast
          rw [← neg_neg (2 * (n : ℂ)), ← hn]
          ring
      · omega
  · refine arch_cases χ ?_
    intro m t h
    rw [test_complex hc] at h
    split at h
    · next ht => exact ⟨m, by simp [holPow, hc, ht]⟩
    · omega

end OAI.NumberTheory.Langlands.LocalChar

namespace OAI.NumberTheory.Langlands.LocalChar

open Langlands

open Langlands.MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ} {x y z : Fin n → LocalChar K}

/-- Twisted gamma product. -/
def gammaProd (x : Fin n → LocalChar K) (η : LocalChar K) :=
  ∏ i, (x i * η).toParam.archGamma

/-- Twisted gamma-divisor tests all agree. -/
def SameTests (x y : Fin n → LocalChar K) : Prop :=
  ∀ η s, (gammaProd x η).ord s = (gammaProd y η).ord s

private theorem cross_pair (χ η : LocalChar K) (k : ℤ) (h : holo χ - holo η = k) :
    χ.toParam.archGamma * η.toParam.archGamma =
      (χ * holPow K (-k)).toParam.archGamma * (η * holPow K k).toParam.archGamma := by
  rw [gamma_mul_holPow, gamma_mul_holPow, Int.cast_neg, zpow_neg,
    show χ.holo + -(k : ℂ) = η.holo by rw [← h]; ring,
    show η.holo + k = χ.holo by rw [← h]; ring]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv]
  abel

theorem Zigzag.gammaProd_eq (h : Zigzag x y) (η : LocalChar K) :
    gammaProd x η = gammaProd y η := by
  induction h with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h h' => exact h.trans h'
  | swap x i j _ =>
    exact (Equiv.prod_comp (Equiv.swap i j) (fun l => (x l * η).toParam.archGamma)).symm
  | cross x y i j hadj k hk hi hj ho =>
    have expand (x : Fin n → LocalChar K) :
        gammaProd x η =
          ((x i * η).toParam.archGamma * (x j * η).toParam.archGamma) *
            ∏ l ∈ (Finset.univ.erase i).erase j, (x l * η).toParam.archGamma := by
      have h : j ∈ Finset.univ.erase i := by simp [show j ≠ i by omega]
      rw [mul_assoc, Finset.mul_prod_erase _ (fun l => (x l * η).toParam.archGamma) h,
        Finset.mul_prod_erase _ (fun l => (x l * η).toParam.archGamma) (Finset.mem_univ i)]
      rfl
    have he : holo (x i * η) - holo (x j * η) = (↑(k.val : ℤ) : ℂ) := by
      rw [holo_mul, holo_mul, add_sub_add_right_eq_sub, hk, Int.cast_natCast]
    rw [expand, expand, hi, hj, mul_right_comm (x i) _ η, mul_right_comm (x j) _ η,
      ← cross_pair _ _ _ he]
    congr 1
    apply Finset.prod_congr rfl
    intro l hl
    obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
    rw [ho l (Finset.mem_erase.mp hl).1 hne]

theorem Zigzag.sameTests (h : Zigzag x y) : SameTests x y := by
  intro η s
  rw [h.gammaProd_eq]

namespace SameTests

theorem trans (h : SameTests x y) (k : SameTests y z) : SameTests x z :=
  fun η s => (h η s).trans (k η s)

theorem tail {x y : Fin (n+1) → LocalChar K} (h : SameTests x y) (he : x 0 = y 0) :
    SameTests (fun i => x i.succ) (fun i => y i.succ) := by
  intro η s
  have e := h η s
  rw [gammaProd, gammaProd, Fin.prod_univ_succ, Fin.prod_univ_succ, he,
    ord_mul, ord_mul] at e
  exact add_left_cancel e

private theorem count_holo (z : Fin n → LocalChar K) (η : LocalChar K) (p : ℂ) :
    (((Finset.univ.val.map (fun i => holo (z i * η))).count p) : ℤ) =
      (gammaProd z η).ord (-p) - (gammaProd z (η * holPow K 1)).ord (-p) := by
  rw [gammaProd, gammaProd, ord_prod, ord_prod, ← Finset.sum_sub_distrib]
  simp only [← mul_assoc, detect_holo]
  suffices ∀ m : Multiset (Fin n),
      (((m.map (fun i => holo (z i * η))).count p) : ℤ) =
        (m.map (fun i => if p = holo (z i * η) then (1:ℤ) else 0)).sum from this _
  intro m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]
    by_cases hp : p = holo (z i * η)
    · simp [hp, add_comm]
    · rw [ite_eq_right hp, zero_add, Multiset.count_cons_of_ne hp]

theorem holoBag_twist (h : SameTests x y) (η : LocalChar K) :
    Finset.univ.val.map (fun i => holo (x i * η)) =
      Finset.univ.val.map (fun i => holo (y i * η)) := by
  ext p
  rw [← Int.ofNat_inj, count_holo, count_holo, h, h]

theorem exists_holo (h : SameTests x y) (i : Fin n) :
    ∃ j, holo (y j) = holo (x i) := by
  have e := h.holoBag_twist 1
  simp only [mul_one] at e
  have : holo (x i) ∈ Finset.univ.val.map (fun j => holo (y j)) := by
    rw [← e]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp this
  exact ⟨j, hj⟩

theorem sum_tailTest (h : SameTests x y) (η : LocalChar K) :
    ∑ i, tailTest (x i * η) = ∑ i, tailTest (y i * η) := by
  have e (s : ℂ) : ∑ i, (x i * η).gammaTail.ord s = ∑ i, (y i * η).gammaTail.ord s := by
    simp only [gammaTail, ord_mul, Finset.sum_add_distrib]
    rw [← ord_prod, ← ord_prod (f := fun i => (y i * η).toParam.archGamma),
      ← gammaProd, ← gammaProd, h]
    congr 1
    have e := congrArg (fun m => (m.map (fun p => (ArchGamma.C p).ord s)).sum)
      (h.holoBag_twist η)
    simp only [Multiset.map_map] at e
    exact e
  unfold tailTest
  split <;> simp only [Finset.sum_sub_distrib, e]

theorem exists_tail_orbit (h : SameTests x y) (i : Fin n) :
    ∃ j k, x i = y j * holPow K k := by
  have hpos : 0 < ∑ j, tailTest (y j * (x i)⁻¹) := by
    rw [← h.sum_tailTest]
    apply Finset.sum_pos' (fun _ _ => tailTest_nonneg _)
    exact ⟨i, Finset.mem_univ _, by rw [mul_inv_cancel]; exact tailTest_one_pos⟩
  obtain ⟨j, hj⟩ : ∃ j, 0 < tailTest (y j * (x i)⁻¹) := by
    by_contra! h
    exact hpos.not_ge (Finset.sum_nonpos (fun j _ => h j))
  obtain ⟨k, hk⟩ := exists_holPow_of_tailTest_pos _ hj
  refine ⟨j, -k, ?_⟩
  rw [holPow_neg, ← hk, mul_comm (y j), mul_inv_rev, inv_inv,
    mul_assoc, inv_mul_cancel, mul_one]

private theorem adjust {x y : Fin (n+1) → LocalChar K} (h : SameTests x y)
    (k : ℤ) (he : x 0 = y 0 * holPow K k) :
    ∃ z : Fin (n+1) → LocalChar K, Zigzag y z ∧ x 0 = z 0 := by
  obtain ⟨i, hi⟩ := h.exists_holo 0
  rw [he, holo_mul, holo_holPow] at hi
  induction i using Fin.cases with
  | zero =>
    have hk : k = 0 := by simpa using hi
    exact ⟨y, .refl _, by simpa [hk] using he⟩
  | succ j =>
    let l : Fin (n+1) := (⟨0, by have := j.isLt; omega⟩ : Fin n).succ
    have hl : l ≠ 0 := Fin.succ_ne_zero _
    let y' := y ∘ Equiv.swap l j.succ
    have h0 : y' 0 = y 0 :=
      congrArg y (Equiv.swap_apply_of_ne_of_ne hl.symm (Fin.succ_ne_zero _).symm)
    have hl' : y' l = y j.succ := congrArg y (Equiv.swap_apply_left ..)
    let z := fun i => if i = 0 then x 0 else if i = l then y' l * holPow K (-k) else y' i
    refine ⟨z, (Zigzag.perm y (Equiv.swap l j.succ)).trans ?_, by simp [z]⟩
    change Zigzag y' z
    apply Zigzag.cross_int 0 l rfl k
    · rw [h0, hl', hi]
    · simp [z, he, h0]
    · simp [z, hl]
    · intro i h₀ h₁
      simp [z, h₀, h₁]

theorem zigzag (h : SameTests x y) : Zigzag x y := by
  induction n with
  | zero =>
    rw [show x = y from funext (fun i => i.elim0)]
    exact .refl _
  | succ n ih =>
    obtain ⟨j, k, hk⟩ := h.exists_tail_orbit 0
    have he : x 0 = (y ∘ Equiv.swap 0 j) 0 * holPow K k := by simpa
    have hperm := Zigzag.perm y (Equiv.swap 0 j)
    obtain ⟨z, hzig, hz⟩ := (h.trans hperm.sameTests).adjust k he
    replace hzig := hperm.trans hzig
    have htail := ih ((h.trans hzig.sameTests).tail hz)
    change Zigzag (Fin.tail x) (Fin.tail z) at htail
    have hcons := htail.cons (x 0)
    rw [Fin.cons_self_tail, hz, Fin.cons_self_tail] at hcons
    exact hcons.trans hzig.symm

end SameTests

theorem zigzag_of_ord_archGamma
    (h : ∀ η : LocalChar K, η.IsUnitary → ∀ s,
      (∏ i, (x i * η).toParam.archGamma).ord s =
      (∏ i, (y i * η).toParam.archGamma).ord s) : Zigzag x y := by
  apply SameTests.zigzag
  intro η s
  have ht (χ : LocalChar K) :
      (χ * η).toParam.archGamma =
        (χ * η.unitaryPart).toParam.archGamma.translate η.exponent := by
    rw [← Param.archGamma_twist, ← mul_one ((χ * η.unitaryPart).toParam),
      ← Param.mul_twist, ← toParam_normPow_arch, ← toParam_mul,
      mul_assoc, unitaryPart, div_mul_cancel]
  simp only [gammaProd, ht, ← map_prod, ord_translate]
  exact h _ η.unitaryPart_isUnitary _

end OAI.NumberTheory.Langlands.LocalChar
