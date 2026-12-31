module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ModelAPI
import OAI.NumberTheory.Langlands.TeichMul

/-!
# Regularity calculations for model tile
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Langlands

open Langlands.AG
open _root_.WittVector (constantCoeff teichmuller)

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
local notation "W" => WittVector p R
local notation "pW" => (p : W)

lemma p_digit_succ (w : W) (i) : (pW * w).digit (i+1) = w.digit i := by
  rw [mul_comm]
  simpa using w.digit_mul_pow_add i 1

lemma p_digit_zero (w : W) : (pW * w).digit 0 = 0 := by
  rw [mul_comm]
  simpa using w.digit_mul_pow_of_lt zero_lt_one

lemma p_dvd_of_zero (w : W) (h : constantCoeff w = 0) : pW ∣ w := by
  obtain ⟨v, hv⟩ := WittVector.exists_digit (p := p) (fun i => w.digit (i+1))
  refine ⟨v, WittVector.ext_digit (fun i => ?_)⟩
  cases i
  · rw [p_digit_zero, w.digit_zero_eq]; exact h
  rw [p_digit_succ, hv]

lemma p_reg : IsRegular pW := by
  rw [Commute.isRegular_iff (fun _ => mul_comm _ _)]
  intro a b e
  refine WittVector.ext_digit (fun i => ?_)
  have e : pW * a = pW * b := e
  rw [← p_digit_succ, ← p_digit_succ b, e]

omit [ZeroCast R p] in
lemma teich_reg {x : R} (h : IsRegular x) : IsRegular (teichmuller p x) := by
  rw [Commute.isRegular_iff (fun _ => mul_comm _ _)]
  intro a b e
  refine WittVector.ext_digit (fun i => h.left ?_)
  beta_reduce at *
  rw [← WittVector.digit_teichmuller_mul, e, WittVector.digit_teichmuller_mul]

lemma standard_regular (q : R) : IsRegular (pW - teichmuller p q) := by
  suffices aux : ∀ w : W, (pW - teichmuller p q) * w = 0 → w = 0 by
    rw [Commute.isRegular_iff (fun _ => mul_comm _ _)]
    intro a b e
    exact sub_eq_zero.mp (aux _ (by rw [mul_sub]; exact sub_eq_zero.mpr e))
  intro w e
  rw [sub_mul, sub_eq_zero] at e
  have hz := p_digit_zero w
  rw [e, WittVector.digit_teichmuller_mul] at hz
  have hd (i) : q * w.digit (i+1) = w.digit i := by
    rw [← WittVector.digit_teichmuller_mul, ← e, p_digit_succ]
  have step (i) (h : q * w.digit i = 0) : w.digit i = 0 := by
    have k : w.digit i ^ 2 = 0 := by
      rw [sq]
      nth_rw 1 [← hd i]
      rw [mul_right_comm, h, zero_mul]
    obtain ⟨z, ez⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
    apply (powMulEquiv R p).injective
    rw [map_zero, powMulEquiv_apply]
    exact (congrArg (fun r : ℕ => w.digit i ^ r) ez).trans (by simp [pow_add, k])
  refine WittVector.ext_digit fun i => ?_
  rw [WittVector.zero_digit]
  induction i with
  | zero => exact step 0 hz
  | succ i ih => exact step _ ((hd i).trans ih)

variable {T : Tile p R}

lemma reflect_reg {A C : Type} [CommRing A] [CommRing C] (f : A →+* C)
    (hf : Function.Injective f) {x} (h : IsRegular (f x)) : IsRegular x := by
  rw [Commute.isRegular_iff (fun _ => mul_comm _ _)]
  intro a b e
  apply hf
  apply h.left
  beta_reduce at *
  rw [← map_mul, e, map_mul]

section
/-!
The following also works in toned subrings: contains the basic data
and tails (`p`-saturated).
-/
variable {A : Type} [CommRing A] (f : A →+* WittVector p R)
  (hf : Function.Injective f)
  (sat : ∀ a, constantCoeff (f a) = 0 → (p : A) ∣ a)
include hf sat

lemma teichPair (good : T.Good) {b e : A}
    (hb : f b = teichmuller p T.t) (he : f e = T.ea) :
    PairReg b ((p : A) - b * e) := by
  have rb : IsRegular b := reflect_reg f hf (hb.symm ▸ teich_reg good.reg_t)
  refine ⟨rb, reflect_reg f hf ?_, ?_⟩
  · rw [map_sub, map_mul, map_natCast, hb, he]; exact good.reg_α
  intro x hx
  obtain ⟨y, hy⟩ := hx
  have hy' : b * (x + e * y) = (p : A) * y := by
    rw [mul_add, hy, sub_mul, mul_assoc, sub_add_cancel]
  obtain ⟨z, hz⟩ := sat (x + e * y) (good.reg_t.left (by
    beta_reduce
    rw [mul_zero, show T.t = constantCoeff (f b) by
      rw [hb]; exact (WittVector.teichmuller_coeff_zero p T.t).symm,
      ← map_mul, ← map_mul, hy', map_mul, map_natCast, map_mul,
      map_natCast, ZeroCast.eq_zero, zero_mul]))

  rw [hz, mul_left_comm] at hy'
  have rp : IsRegular (p : A) := reflect_reg f hf (by rw [map_natCast]; exact p_reg)
  have yw : b * z = y := rp.left hy'
  refine ⟨z, rb.left ?_⟩
  beta_reduce
  rw [mul_left_comm, yw, hy]

lemma gapPair (good : T.Good) {b g e : A}
    (hb : f b = teichmuller p T.t) (hg : f g = T.eg) (he : f e = T.ea)
    (unit : IsUnit (e-g)) :
    PairReg ((p : A) - b * g) ((p : A) - b * e) := by
  have pr := teichPair f hf sat good hb he
  refine ⟨reflect_reg f hf ?_, pr.snd, ?_⟩
  · rw [map_sub, map_mul, map_natCast, hb, hg]; exact good.reg_γ
  intro x hx
  apply pr.sep
  apply unit.dvd_mul_left.mp
  rw [← mul_assoc, mul_comm _ b, mul_sub, show b * e - b * g = _ from
    (sub_sub_sub_cancel_left (b*g) (b*e) (p:A)).symm, sub_mul]
  exact dvd_sub hx (dvd_mul_right ..)
end

lemma Tile.Good.teichPair (good : T.Good) : PairReg (teichmuller p T.t) T.α :=
  Exchange.teichPair (RingHom.id W) (fun _ _ => id) p_dvd_of_zero good rfl rfl

lemma Tile.Good.pairReg (good : T.Good) : PairReg T.γ T.α :=
  gapPair (RingHom.id W) (fun _ _ => id) p_dvd_of_zero good rfl rfl rfl good.unit

lemma PairReg.quot_regular {A : Type} [CommRing A] {z w : A} (h : PairReg z w) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {w}) z) := by
  rw [Commute.isRegular_iff (fun _ => mul_comm _ _)]
  intro a b e
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  apply h.sep
  rwa [← Ideal.mem_span_singleton, mul_sub, ← Ideal.Quotient.eq, map_mul, map_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
