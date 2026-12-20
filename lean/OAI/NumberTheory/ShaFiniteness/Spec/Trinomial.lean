module

public import OAI.NumberTheory.ShaFiniteness.Pad.Defs
import OAI.NumberTheory.RankCircuits.Place.Uniformizer

/-!
# The small unit trinomial
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits Real Polynomial

/-- A root of Xⁿ − (w X + 1). -/
def Root {R : Type*} [CommRing R] (n : ℕ) (w x : R) : Prop :=
  x ^ n = w * x + 1

lemma Root.eq {R : Type*} [CommRing R] {n} {w x : R} (h : Root n w x) :
    x ^ n - 1 = w * x := sub_eq_iff_eq_add.mpr h

lemma Root.map {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    {n} {w x : R} (h : Root n w x) (f : F) :
    Root n (f w) (f x) := by rw [Root, ← map_pow, h, map_add, map_mul, map_one]

variable {n : ℕ} {p : Nat.Primes}

lemma exists_root {w : ℂ} (hw : w ∈ alg) (hn : 1 < n) :
    ∃ x ∈ alg, Root n w x := by
  let a : alg := ⟨w,hw⟩
  have : IsAlgClosed alg := by unfold alg; exact (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (X ^ n - (C a * X + 1)) (by
    apply ne_of_gt
    rw [← natDegree_pos_iff_degree_pos, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    · omega
    · rw [natDegree_X_pow]
      exact lt_of_le_of_lt (by compute_degree!) hn)
  have h : Root n a x := by simpa [Root, IsRoot, sub_eq_zero] using hx
  exact ⟨x,x.property,h.map alg.val⟩

lemma Root.arch {w x : ℂ} (h : Root n w x) (hn : 1 < n) (hw : ‖w‖ + 1 ≤ exp 1 ^ (n-1)) :
    ‖x‖ ≤ exp 1 := by
  by_contra! H
  have hx := (one_lt_exp_iff.mpr zero_lt_one).trans H
  have : ‖x‖ ^ n < ‖x‖ ^ n :=
    calc
      _ ≤ ‖w‖ * ‖x‖ + 1 := by
        rw [← norm_pow, h, ← norm_mul, ← norm_one (α:=ℂ)]
        exact norm_add_le ..
      _ < (‖w‖ + 1) * ‖x‖ := by simpa [add_mul] using hx
      _ ≤ ‖x‖ ^ (n-1) * ‖x‖ := by gcongr; exact hw.trans (by gcongr)
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hn.le]
  exact this.false

open IsUltrametricDist
variable {w x y : Cp p}

lemma Root.unit (h : Root n w x) (hn : 1 < n) (hw : ‖w‖ ≤ 1) : ‖x‖ = 1 := by
  have le : ‖w * x‖ ≤ ‖x‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hw
  rcases lt_trichotomy 1 ‖x‖ with lo|eq|hi
  · have lt : ‖x‖ < ‖x ^ n‖ := by simpa using pow_lt_pow_right₀ lo hn
    rw [h] at lt
    exact (lt.not_ge ((norm_add_le_max ..).trans (max_le le (by simpa using lo.le)))).elim
  · exact eq.symm
  · have one : ‖x ^ n‖ = ‖(1 : Cp p)‖ :=
      cp_norm_eq_of_sub_lt (by rw [h.eq, norm_one]; exact le.trans_lt hi)
    rw [norm_pow, norm_one] at one
    exact ((pow_lt_one₀ (norm_nonneg _) hi (by omega)).ne one).elim

private lemma geometric (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) (k : ℕ) :
    ∃ z, (x ^ k - y ^ k) * y = z * (x-y) ∧ ‖z - k * y ^ k‖ < 1 := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,lt⟩ := ih
    refine ⟨z*x + y^k*y, ?_, ?_⟩
    · rw [pow_succ, pow_succ]
      linear_combination x * hz
    rw [show _ - ((k+1 : ℕ) : Cp p) * y^(k+1) =
        (z - k*y^k) * x + (k*y^k) * (x-y) by push_cast; ring]
    refine (norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
    · rwa [norm_mul, hx, mul_one]
    · rw [norm_mul, norm_mul, norm_pow, hy, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (natCast_mem (cpInt p) k)) h

lemma cp_pow_diff (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) (hn : ¬ p.val ∣ n) :
    ‖x ^ n - y ^ n‖ = ‖x-y‖ := by
  obtain ⟨z,hz,lt⟩ := geometric hx hy h n
  have one : ‖n * y ^ n‖ = 1 := by simp [hy, cp_norm_nat_unit.mpr hn]
  have norm := (cp_norm_eq_of_sub_lt (lt.trans_eq one.symm)).trans one
  simpa [hy,norm] using congrArg Norm.norm hz

lemma Root.unique (hx : Root n w x) (hy : Root n w y) (h : ‖x-y‖ < 1)
    (hw : ‖w‖ < 1) (hn : 1 < n) (hp : ¬ p.val ∣ n) :
    x = y := by
  by_contra ne
  have eq := cp_pow_diff (hx.unit hn hw.le) (hy.unit hn hw.le) h hp
  rw [hx, hy, add_sub_add_right_eq_sub, ← mul_sub, norm_mul] at eq
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) hw).ne eq

end OAI.NumberTheory.ShaFiniteness.Spec
