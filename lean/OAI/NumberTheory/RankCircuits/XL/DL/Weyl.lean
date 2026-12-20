module
public import OAI.NumberTheory.RankCircuits.XL.DL.Cells

/-!
# A finite group class averaging identity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes} {R : Type}

/-- Centrally invariant class function. -/
structure Central (f : G q → R) : Prop where
  conj {X Y} : IsConj X Y → f X = f Y
  scalar' (X s) : f (X * scalar s) = f X

namespace Central

open Strings
variable {f : G q → R} (h : Central f)
include h

theorem inv (X) : f X⁻¹ = f X :=
  (h.scalar' ..).symm.trans (h.conj (adj_conj X))

theorem symm_pow {X} {N : ℕ} {s} (e : X ^ N = scalar s)
    {i} (hi : i ≤ N) : f (X ^ (N-i)) = f (X ^ i) := by
  rw [← h.inv (X ^ i),← h.scalar' (X ^ i)⁻¹ s,← e]
  congr 1
  rw [eq_inv_mul_iff_mul_eq,← pow_add,Nat.add_sub_cancel' hi]

variable [CommRing R]

theorem upper_total :
    ∑ x : k q, f (upper x) = q.val * f (u q) + (f 1 - f (u q)) := by
  classical
  have e x : f (upper x) = f (u q) + if x = 0 then f 1 - f (u q) else 0 := by
    split
    · next hx => rw [hx,upper_zero]; ring
    · next hx => rw [h.conj (u_conj hx),add_zero]
  rw [sum_congr rfl (fun x _ => e x)]
  simp [sum_add_distrib]


variable (S : Strings q)

theorem D_upper_total (i : Fin (n q)) :
    ∑ x : k q, f (S.D ^ i.val * upper x) =
      q.val * f (S.D ^ i.val) +
      if i = 0 then n q * (f (u q) - f 1) else 0 := by
  split
  · next e =>
    subst i
    simp only [Fin.val_zero,pow_zero,one_mul]
    rw [h.upper_total,cast_n]
    ring
  · next ne => simp [fun x => h.conj (S.D_upper ne x)]

theorem little_total :
    ∑ p : Little q, f (S.above p.1 p.2.1 p.2.2) =
      n q * (q.val * ∑ i ∈ range (n q), f (S.D ^ i) +
        n q * (f (u q) - f 1)) := by
  simp_rw [Fintype.sum_prod_type, above, h.scalar', sum_const,card_univ,
    card_units,nsmul_eq_mul,h.D_upper_total]
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  simp [← Fin.sum_univ_eq_sum_range]

omit h in
theorem tempered_total {r} [NeZero r] (X : G q) :
    ∑ i : Fin r, f (tempered X i) =
      ∑ i ∈ range r, f (X ^ i) + (f (u q) - f 1) := by
  have e (i : Fin r) :
      f (tempered X i) = f (X ^ i.val) + if i = 0 then f (u q) - f 1 else 0 := by
    unfold tempered; split
    · next k => rw [k,Fin.val_zero,pow_zero]; ring
    · rw [add_zero]
  simp [e,sum_add_distrib,← Fin.sum_univ_eq_sum_range]


theorem companion_total :
    2 * ∑ l : Key q, f (companion l) =
      n q *
        ((∑ i ∈ range (n q), f (S.D ^ i) + (f (u q) - f 1)) +
        (∑ i ∈ range (m q), f (S.B ^ i) + (f (u q) - f 1))) := by
  rw [← S.sum_label (fun l => f (companion l)),Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp_rw [fun i s => h.conj (S.tag_D i s), fun i s => h.conj (S.tag_B i s),
    h.scalar',sum_const,card_univ,card_units,nsmul_eq_mul,← mul_sum,tempered_total]
  rw [← mul_add]

theorem total_raw :
    ∑ X : G q, f X =
      n q * (q.val * ∑ l : Key q, f (companion l)) +
      n q * (q.val * ∑ i ∈ range (n q), f (S.D ^ i) +
        n q * (f (u q) - f 1)) := by
  have k l c a : f (below l c a) = f (companion l) := by
    have e := companion_conj (not_scalar (below_c l c a))
    rw [below_key] at e
    exact h.conj e.symm
  rw [← Equiv.sum_comp (Equiv.ofBijective _ S.cover_bij) f,
    Fintype.sum_sum_type,← h.little_total S]
  congr 1
  change ∑ p : Big q, f (below p.1 p.2.1 p.2.2) = _
  simp_rw [Fintype.sum_prod_type,k,sum_const,card_univ,card_units,card_k,nsmul_eq_mul,← mul_sum]


omit h [CommRing R] in
theorem card_formula (S : Strings q) :
    Nat.card (G q) = q.val * m q * (n q)^2 := by
  rw [Nat.card_eq_fintype_card,← Fintype.card_congr (Equiv.ofBijective _ S.cover_bij)]
  simp only [Fintype.card_sum, Big, Little, Key, Fintype.card_prod, Fintype.card_fin,
    card_k, card_units]
  unfold m; ring

end Central

/-- The class averaging formula for a center-invariant class function. -/
theorem Central.weyl [Field R] [CharZero R] {f : G q → R} (h : Central f) (S : Strings q) :
    2 * ((Nat.card (G q) : R)⁻¹ * ∑ X : G q, f X) =
      (n q : R)⁻¹ * ∑ i ∈ range (n q), f (S.D ^ i) +
      (m q : R)⁻¹ * ∑ i ∈ range (m q), f (S.B ^ i) +
      (2 * (q.val : R)⁻¹) * (f (u q) - f 1) := by
  rw [h.total_raw S,Central.card_formula S]
  have a := h.companion_total S
  push_cast
  have on : (n q : R) ≠ 0 := NeZero.ne _
  have om : (m q : R) ≠ 0 := NeZero.ne _
  have oq : (q.val : R) ≠ 0 := NeZero.ne _
  field_simp

  rw [cast_n] at a
  rw [cast_n,cast_m]
  linear_combination (q.val : R) * a

end OAI.NumberTheory.RankCircuits.XL.DL
