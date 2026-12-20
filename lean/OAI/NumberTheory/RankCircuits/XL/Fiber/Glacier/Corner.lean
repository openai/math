module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Charts
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology

/-!
Graph-type reads: principal congruence vectors detected by upper averages.
This uses a one-line Manin identity: summing over upper and lower
unipotents and pairing inversely gives `q+1` times the original read.
-/

open Finset

variable {q : Primes} {A : Type*} [AddCommGroup A] {F : Gq q → A}

omit [AddCommGroup A] in
private lemma lift_upper
    (lev : ∀ g k, k ∈ ball q 1 → F (g * kin q k) = F g)
    (k : Kq q) (i : ZMod q) (x : ℤ_[q]) (hx : PadicInt.toZMod x = i) :
    F (upper (i.val : ℚ_[q]) * kin q k) = F (upper (x : ℚ_[q]) * kin q k) := by
  let a := (i.val : ℤ_[q])
  have e : residue q 1 a = residue q 1 x := by
    rw [residue_eq_iff, pow_one, ← toZMod_eq_zero]
    simp [a, hx]
  have e1 : Kq.res q 1 (upper a) = Kq.res q 1 (upper x) := by ext <;> simp [e]
  have e2 : (upper x * k)⁻¹ * (upper a * k) ∈ ball q 1 := by simp [mem_ball, e1]
  have f := lev (kin q (upper x * k)) _ e2
  rw [← map_mul, mul_inv_cancel_left] at f
  simpa only [a, map_mul, kin_upper, PadicInt.coe_natCast] using f

/-- Principal detection, allowing tolerance `r` on the averages. -/
lemma Arc.principal (h : Arc F)
    (lev : ∀ g k, k ∈ ball q 1 → F (g * kin q k) = F g)
    (r : ℕ)
    (e : ∀ k : Kq q, r • (∑ i : ZMod q, F (upper (i.val : ℚ_[q]) * kin q k)) = 0)
    (k : Kq q) :
    (r * (q.val + 1)) • F (kin q k) = 0 := by
  let s := (Equiv.inv (ZMod q)).trans (Equiv.neg _)
  let g := kin q k
  have step (i : ZMod q) :
      F (upper (i.val : ℚ_[q]) * g) -
        F (upper ((s i).val : ℚ_[q]) * kin q (turn * k)) =
      F g + if i = 0 then F g else 0 := by
    rw [map_mul, kin_turn]
    change F _ - F (_ * (turn * g)) = _
    by_cases hi : i = 0
    · subst i
      simp [s, h.skew]
    rw [ite_eq_right hi, add_zero]
    have u : IsUnit (i.val : ℤ_[q]) := by
      rw [padic_isUnit]
      simpa using hi
    obtain ⟨y, hy⟩ := u.exists_right_inv
    have hy' := congrArg PadicInt.toZMod hy
    rw [map_mul, map_one, map_natCast, ZMod.natCast_zmod_val] at hy'
    have hs : PadicInt.toZMod (-y) = s i := by
      simpa [s] using (eq_inv_of_mul_eq_one_right hy')
    change F _ - F (_ * (turn * kin q k)) = _
    rw [← kin_turn (q:=q), ← map_mul, lift_upper lev (turn * k) _ (-y) hs,
        map_mul, kin_turn, PadicInt.coe_neg]
    let z := (y : ℚ_[q])
    have rot : upper (-z) * turn = turn * lower z := by ext <;> simp
    rw [← mul_assoc, rot, mul_assoc, h.skew, sub_neg_eq_add]
    exact h.split _ _ (by unfold z; rw [← PadicInt.coe_natCast, ← PadicInt.coe_mul, hy]; simp) g
  have z := sum_congr (s₁ := univ) rfl (fun i _ => step i)
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, sum_ite_eq', ite_eq_left (mem_univ _),
      ← succ_nsmul, sum_sub_distrib, s.sum_comp
        (fun i => F (upper (i.val : ℚ_[q]) * kin q (turn * k)))] at z
  unfold g at z
  rw [mul_smul, ← z, smul_sub, e, e, sub_self]
