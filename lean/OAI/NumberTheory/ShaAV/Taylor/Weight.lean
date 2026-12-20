module

public import OAI.NumberTheory.ShaAV.Taylor.Index
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum

public section
noncomputable section
namespace SAV.Taylor

section Simplex

variable (σ : Type*) (n : ℕ)

/-- Count monomials of a given exact total degree. -/
theorem card_degree_eq [Finite σ] :
    Nat.card {d : σ →₀ ℕ // d.degree = n} = (Nat.card σ).multichoose n := by
  classical
  letI := Fintype.ofFinite σ
  let s := (Finset.univ (α := σ)).finsuppAntidiag n
  let e : {d : σ →₀ ℕ // d.degree = n} ≃ s :=
    Equiv.subtypeEquivRight fun d ↦ by
      change d.degree = n ↔ d ∈ s
      simp [s, Finsupp.degree_eq_sum, Finset.mem_finsuppAntidiag]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp [s, Finset.card_finsuppAntidiag_nat_eq_multichoose]

private def simplexEquiv :
    {d : σ →₀ ℕ // d.degree ≤ n} ≃
      Σ k : Fin (n + 1), {d : σ →₀ ℕ // d.degree = k.val} where
  toFun := fun ⟨d, hd⟩ ↦ ⟨⟨d.degree, Nat.lt_succ_of_le hd⟩, ⟨d, rfl⟩⟩
  invFun := fun ⟨k, ⟨d, hd⟩⟩ ↦ ⟨d, hd.trans_le (Nat.le_of_lt_succ k.isLt)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨d, hd⟩⟩
    change d.degree = k at hd
    subst k; rfl

theorem card_degree_le [Finite σ] :
    Nat.card {d : σ →₀ ℕ // d.degree ≤ n} =
      (n + Nat.card σ).choose (Nat.card σ) := by
  haveI (k : ℕ) : Finite {d : σ →₀ ℕ // d.degree = k} := Finsupp.finite_of_degree_eq k
  rw [Nat.card_congr (simplexEquiv σ n), Nat.card_sigma]
  simp only [card_degree_eq]
  rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_multichoose]

theorem card_idx_one [Finite σ] :
    Nat.card (idx (1 : σ → ℕ) n) = (n + Nat.card σ).choose (Nat.card σ) := by
  rw [Nat.card_congr (idx.equivSubtype _ n), ← card_degree_le, Finsupp.degree_eq_weight_one]
  rfl

end Simplex

variable {σ : Type*} (z : σ) {e m : ℕ}

variable (e) in
theorem weight_weights_of_zero {d : σ →₀ ℕ} (hz : d z = 0) :
    d.weight (weights z e) = e * d.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hne : i ≠ z := fun h ↦ (Finsupp.mem_support_iff.mp hi) (h ▸ hz)
  dsimp only
  rw [weights_of_ne _ hne, smul_eq_mul, mul_comm]

variable (e) in
theorem weight_weights (d : σ →₀ ℕ) :
    d.weight (weights z e) = d z + e * (d.erase z).degree := by
  conv_lhs => rw [← Finsupp.single_add_erase z d]
  rw [map_add, Finsupp.weight_single, weights_self, smul_eq_mul, mul_one,
    weight_weights_of_zero z e Finsupp.erase_same]

private def splitExp (he : 0 < e) : (σ →₀ ℕ) ≃ Fin e × (σ →₀ ℕ) where
  toFun d := (⟨d z % e, Nat.mod_lt _ he⟩, d.update z (d z / e))
  invFun p := p.2.update z (p.1.val + e * p.2 z)
  left_inv d := by
    classical
    simp [Nat.mod_add_div]
  right_inv := by
    classical
    rintro ⟨r, d⟩
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt,
      Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt r.isLt]

private theorem weight_iff (he : 0 < e) (hm : 0 < m) (d : σ →₀ ℕ) :
    d.weight (weights z e) ≤ e * m - 1 ↔ (splitExp z he d).2.degree ≤ m - 1 := by
  have key : d.weight (weights z e) / e = (splitExp z he d).2.degree := by
    rw [weight_weights, Nat.add_mul_div_left _ _ he]
    change _ = (d.update z (d z / e)).degree
    rw [Finsupp.update_eq_single_add_erase, map_add, Finsupp.degree_single]
  have hp := Nat.mul_pos he hm
  rw [← key]
  have := Nat.div_lt_iff_lt_mul (x := d.weight (weights z e)) (y := m) he
  rw [mul_comm m] at this
  omega

private def packetEquiv (he : 0 < e) (hm : 0 < m) :
    idx (weights z e) (e * m - 1) ≃ Fin e × {d : σ →₀ ℕ // d.degree ≤ m - 1} := by
  refine (idx.equivSubtype _ _).trans ?_
  let q := {p : Fin e × (σ →₀ ℕ) // p.2.degree ≤ m - 1}
  refine Equiv.trans (β := q) ((splitExp z he).subtypeEquiv (weight_iff z he hm)) ?_
  exact
    { toFun := fun ⟨(r, d), hd⟩ ↦ (r, ⟨d, hd⟩)
      invFun := fun (r, ⟨d, hd⟩) ↦ ⟨(r, d), hd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Packet cardinality at cutoff `e*m - 1` for the standard weights. -/
theorem card_idx_weights [Finite σ] (he : 0 < e) (hm : 0 < m) :
    Nat.card (idx (weights z e) (e * m - 1)) =
      e * (m - 1 + Nat.card σ).choose (Nat.card σ) := by
  rw [Nat.card_congr (packetEquiv z he hm), Nat.card_prod, Nat.card_fin, card_degree_le]

/-- Variant using finite ordinal variables and last-index test. -/
theorem card_idx_last {g : ℕ} (hg : 0 < g) (he : 0 < e) (hm : 0 < m) :
    Nat.card (idx (fun i : Fin g ↦ if i.val + 1 = g then 1 else e) (e * m - 1)) =
      e * (m - 1 + g).choose g := by
  let i : Fin g := ⟨g - 1, by omega⟩
  have hw : (fun j : Fin g ↦ if j.val + 1 = g then 1 else e) = weights i e := by
    funext j
    have : j.val + 1 = g ↔ j = i := by
      rw [Fin.ext_iff]
      change _ ↔ j.val = g - 1
      omega
    simp only [weights_apply, this]
  rw [hw, card_idx_weights i he hm, Nat.card_fin]

end SAV.Taylor
