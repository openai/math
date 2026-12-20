module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Gamma
public import OAI.NumberTheory.RankCircuits.XL.Auto.Integral
public import OAI.NumberTheory.RankCircuits.XL.Auto.LoopLaw

/-!
# Cuspidal powers run through deeper level stabilizers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

lemma GammaQ_infty_shape {N : ℕ} (h : 2 < N) {x : QG}
    (m : x ∈ GammaQ N) (e : x • (∞ : P) = ∞) :
    ∃ b : ℤ, x = QG.upper (N * (b : ℚ)) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨γ,rfl⟩ := GammaQ.exists_sgQ m
  rw [sgQ_mem_GammaQ] at m
  have c : γ 1 0 = 0 := by simpa using e
  have ad : γ 0 0 * γ 1 1 = 1 := by
    simpa only [Matrix.det_fin_two,c,mul_zero,sub_zero] using γ.property
  have a : γ 0 0 = 1 := by
    have u : IsUnit (γ 0 0) := isUnit_iff_exists_inv.mpr ⟨_,ad⟩
    refine (Int.isUnit_iff.mp u).resolve_right (fun z => ?_)
    have l : (-1 : ZMod N) = 1 := by simpa [z] using congrArg GL2.a m
    have d : N ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      norm_num
      linear_combination -l
    exact Nat.not_succ_le_self _ (h.trans_le (Nat.le_of_dvd (by decide) d))
  have d : γ 1 1 = 1 := by simpa [a] using ad
  have b : (N : ℤ) ∣ γ 0 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg GL2.b m
  obtain ⟨b,hb⟩ := b
  exact ⟨b,by ext <;> simp [a,hb,c,d]⟩

lemma GammaQ_upper (N : ℕ) [NeZero N] (b : ℤ) : QG.upper (N * (b : ℚ)) ∈ GammaQ N := by
  have h : sgQ (SG.upper (N * b)) ∈ GammaQ N := by rw [sgQ_mem_GammaQ]; simp
  simpa using h

lemma QG.upper_pow (x : ℚ) (n : ℕ) : QG.upper x ^ n = QG.upper (n * x) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; rfl
  | succ n ih => rw [pow_succ,ih,← QG.upper_add,Nat.cast_succ,add_mul,one_mul]

lemma GammaQ_root {N B : ℕ} (h : 2 < B * N) {x : QG}
    (m : x ∈ GammaQ (B * N)) (y : P) (e : x • y = y) :
    ∃ z ∈ GammaQ N, z ^ B = x := by
  have : NeZero N := ⟨fun n => by rw [n,mul_zero] at h; omega⟩
  obtain ⟨γ,rfl⟩ := exists_sgQ_infty y
  obtain ⟨b,r⟩ := GammaQ_infty_shape h (GammaQ.conj_sgQ γ⁻¹ m)
    (by rwa [map_inv,inv_inv,mul_smul,mul_smul,inv_smul_eq_iff])
  refine ⟨_,GammaQ.conj_sgQ γ (GammaQ_upper N b), ?_⟩
  rw [map_inv,inv_inv,Nat.cast_mul,mul_assoc (B : ℚ)] at r
  rw [conj_pow,QG.upper_pow,← r]
  simp [mul_assoc]

lemma par_deepen {W : Type*} [AddCommGroup W] {N B : ℕ} (h : 2 < B * N) (f : QG → W)
    (mul : ∀ γ ∈ GammaQ N, ∀ δ ∈ GammaQ N, f (γ * δ) = f γ + f δ)
    (bound : ∀ γ ∈ GammaQ N, B • f γ = 0) :
    Par (B * N) f := by
  have i := GammaQ_anti (N := B * N) (by omega) (dvd_mul_left N B)
  refine ⟨fun _ m _ k => mul _ (i m) _ (i k), fun x m y e => ?_⟩
  obtain ⟨z,hz,rfl⟩ := GammaQ_root h m y e
  have pow (n : ℕ) : f (z ^ n) = n • f z := by
    induction n with
    | zero =>
      simpa using (mul _ hz _ (Subgroup.one_mem _)).symm
    | succ n ih =>
      rw [pow_succ,mul _ ((GammaQ N).pow_mem hz n) _ hz,ih,succ_nsmul]
  rw [pow,bound _ hz]

end OAI.NumberTheory.RankCircuits.XL.Auto
