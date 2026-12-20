module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Solid

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

lemma three_cases (h : p.val = 3) : ∀ a : ZMod p, a = 0 ∨ a = -1 ∨ a = 1 := by
  obtain ⟨_,_⟩ := p
  cases h
  exact (show ∀ a : ZMod 3, a = 0 ∨ a = -1 ∨ a = 1 by decide)

lemma five_cases (h : p.val = 5) : ∀ a : ZMod p, a = 0 ∨ a = -1 ∨ a = 1 ∨ a = 2 ∨ a = -2 := by
  obtain ⟨_,_⟩ := p
  cases h
  exact (show ∀ a : ZMod 5, a = 0 ∨ a = -1 ∨ a = 1 ∨ a = 2 ∨ a = -2 by decide)

lemma three_two (h : p.val = 3) : (2 : ZMod p) = -1 := by
  obtain ⟨_,_⟩ := p
  cases h
  exact (show (2 : ZMod 3) = -1 by decide)

namespace Two

variable {K : Type*} [Field K] {A B : Mat K}

lemma mirror (d : A.det = 1) (h : A * B = 1) : B.trace = A.trace := by
  have e := tr_step d B
  rw [pow_two,mul_assoc,h,mul_one,tr_one] at e
  linear_combination e

lemma zero_sq (d : A.det = 1) (t : A.trace = 0) : A^2 = -1 := by
  rw [sq,t,d,zero_smul,one_smul,zero_sub]

lemma cubed (d : A.det = 1) (t : A.trace = -1) : A^3 = 1 := by
  rw [pow_succ,sq,t,d,neg_one_smul,one_smul,sub_mul,one_mul,neg_mul,
    ← pow_two,sq,t,d,neg_one_smul,one_smul]
  abel

variable [CharZero K] [IsAlgClosed K]

lemma cube_value (d : A.det = 1) (h : A^3 = 1) (hn : A ≠ 1) : A.trace = -1 := by
  have s := zero_sum d (by decide) h hn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, tr_one, pow_one] at s
  rw [mirror d (by rw [← pow_succ', h] : A * A^2 = 1)] at s
  linear_combination s / 2

lemma fifth_value (d : A.det = 1) (h : A^5 = 1) (hn : A ≠ 1) :
    A.trace^2 + A.trace - 1 = 0 := by
  have s := zero_sum d (by decide) h hn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, tr_one, pow_one] at s
  have d2 : (A^2).det = 1 := by rw [Matrix.det_pow,d,one_pow]
  rw [mirror d (by rw [← pow_succ', h] : A * A^4 = 1),
    mirror d2 (by rw [← pow_add,h] : A^2 * A^3 = 1), tr_sq, d] at s
  linear_combination s / 2
end Two

lemma two_ink : IsInk (2 : QL p) := by
  rw [← one_add_one_eq_two]; exact IsInk.one.add .one

namespace Aligned

variable {M N : Mat (QL p)} {A : Mat (ZMod p)} (e : Aligned M A) (f : Aligned N A)
include e

lemma zero_sq (t : A.trace = 0) : M^2 = -1 :=
  (e.power 2).minus (Two.zero_sq e.det₀ t)

lemma zero (t : A.trace = 0) : M.trace = 0 := by
  have h := Two.tr_sq M
  rw [e.zero_sq t, Matrix.trace_neg, Two.tr_one, e.det] at h
  exact sq_eq_zero_iff.mp (by linear_combination -h)

lemma cubic (t : A.trace = -1) (hn : A ≠ 1) : M.trace = -1 :=
  Two.cube_value e.det (e.period 3 (Two.cubed e.det₀ t)) (mt e.one.mp hn)

lemma five_one (hp : p.val = 5) (t : A.trace = 2) (hi : IsInk M.trace) : M = 1 := by
  by_contra hn
  have hm := e.period p.val (by
    rw [Two.pow_unip (Two.tr_two e.det₀ t), ZMod.natCast_self, zero_smul, add_zero])
  have v := Two.fifth_value e.det (hp ▸ hm) hn
  have hs : Reduces (2*M.trace + 1) 0 := by
    have h := (two_red.mul e.red.trace).add .one
    have eq : (2 : ZMod p)*2+1 = p.val := by
      rw [congrArg (Nat.cast : ℕ → ZMod p) hp]; norm_num
    rw [t,eq,ZMod.natCast_self] at h
    exact h
  have hb := ink_gap ((two_ink.mul hi).add .one) hs
  have k : (2*M.trace+1)*(2*M.trace+1) = p.val := by
    rw [hp]; push_cast
    linear_combination 4*v
  exact (short hb hb).ne (congrArg _ k)

include f

lemma negative (t : A.trace = -1) : M.trace = N.trace := by
  by_cases h : A = 1
  · rw [e.one.mpr h, f.one.mpr h]
  rw [e.cubic t h, f.cubic t h]

lemma positive (t : A.trace = 1) : M.trace = N.trace := by
  simpa using e.neg.negative f.neg (by rw [Matrix.trace_neg, t])

lemma three (hp : p.val = 3) : M.trace = N.trace := by
  rcases three_cases hp A.trace with t|t|t
  · rw [e.zero t, f.zero t]
  · exact e.negative f t
  · exact e.positive f t

lemma five (hp : p.val = 5) (hi : IsInk M.trace) : M.trace = N.trace := by
  rcases five_cases hp A.trace with t|t|t|t|t
  · rw [e.zero t, f.zero t]
  · exact e.negative f t
  · exact e.positive f t
  · have h := e.five_one hp t hi
    rw [h,f.one.mpr (e.one.mp h)]
  · have h := e.neg.five_one hp (by rw [Matrix.trace_neg,t,neg_neg])
      (by rw [Matrix.trace_neg]; exact hi.neg)
    exact congrArg _ (neg_injective (h.trans (f.neg.one.mpr (e.neg.one.mp h)).symm))

end Aligned

variable (hq : q ≠ p) {r : LRes p q} (hm : r.Mild) (hs : ¬r.ScalarI)
include hq hm hs

lemma tau_conflict (Z : Lifting r) (hf : ¬Z.FinIn) :
    r.Tame ∧ Z.tr (tau q) = 2 ∧ r.tr (tau q) = 2 ∧ r.rho (tau q) ≠ 1 := by
  have h := infinite_profile hq Z hm hf
  have ht := (tame_of_two hq Z h).res
  have t := two Z h (tau_mem q)
  exact ⟨ht,t,reduced_two Z t,fun e => hs (scalar_of_ur (ur_r ht e))⟩

lemma five_conflict (hp : p.val = 5) (Y Z : Lifting r) (hy : Y.Solid) (hf : Y.FinIn) :
    Z.FinIn := by
  by_contra h
  obtain ⟨-, -, t, hn⟩ := tau_conflict hq hm hs Z h
  have e := solid_aligned (by omega) hq Y hy hf (tau_mem q)
  exact hn (e.one.mp (e.five_one hp t (hy.tr _)))

lemma five_match (hp : p.val = 5) (Y Z : Lifting r) (hy : Y.Solid) (hz : Z.Solid) :
    Y.profile = Z.profile := by
  by_cases h : Y.FinIn
  · have k := five_conflict hq hm hs hp Y Z hy h
    have hh : 3 ≤ p.val := by omega
    exact funext fun i => (solid_aligned hh hq Y hy h i.2).five
      (solid_aligned hh hq Z hz k i.2) hp (hy.tr _)
  · rw [infinite_profile hq Y hm h,
      infinite_profile hq Z hm (mt (five_conflict hq hm hs hp Z Y hz) h)]

lemma mismatch (hp : p.val = 3) (Y Z : Lifting r) (hy : Y.Solid) (hz : Z.Solid)
    (hf : Y.FinIn) (hne : Y.profile ≠ Z.profile) :
    r.Tame ∧ Y.tr (tau q) = -1 ∧ Z.tr (tau q) = 2 := by
  have h : ¬Z.FinIn := fun k => hne (funext fun i =>
    (solid_aligned hp.ge hq Y hy hf i.2).three (solid_aligned hp.ge hq Z hz k i.2) hp)
  obtain ⟨ht,t,u,hn⟩ := tau_conflict hq hm hs Z h
  exact ⟨ht,(solid_aligned hp.ge hq Y hy hf (tau_mem q)).cubic (u.trans (three_two hp)) hn,t⟩
