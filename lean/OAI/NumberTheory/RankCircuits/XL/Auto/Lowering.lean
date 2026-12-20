module

public import OAI.NumberTheory.RankCircuits.XL.Auto.UpLevel

/-!
# Trace down one step of flag level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Hecke

variable (q : Primes) (n : ℕ)

lemma lower_mem (i : Fin q.val) : lower q n i ∈ flag q n := by
  rw [mem_flag, lower, GL2.lower_c, residue_eq_zero_iff]
  exact dvd_mul_left ..

lemma inv_lower_mem (k : Kq q) (c : ℤ_[q]) (hc : k.c = c * q.val ^ n)
    (i : Fin q.val) :
    (lower q n i)⁻¹ * k ∈ flag q (n+1) ↔
      PadicInt.toZMod c = i.val * PadicInt.toZMod k.a := by
  have hp : (q.val : ℤ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
  have e : ((lower q n i)⁻¹ * k).c =
      (q.val : ℤ_[q]) ^ n * (c - i.val * k.a) := by
    simp [lower,← GL2.lower_neg,hc]; ring
  rw [mem_flag,e,residue_eq_zero_iff,pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ hp), ← toZMod_eq_zero,
    map_sub,map_mul,map_natCast,sub_eq_zero]

lemma lower_reps (hn : n ≠ 0) :
    Reps (flag q n) (flag q (n+1)) (lower q n) where
  mem := lower_mem q n
  cover k hk := by
    change k ∈ flag q n at hk
    have a := (padic_isUnit _ _).mp (units_of_flag hn hk).1
    rw [mem_flag,residue_eq_zero_iff] at hk
    obtain ⟨c,e⟩ := hk
    let z := PadicInt.toZMod c / PadicInt.toZMod k.a
    refine ⟨⟨z.val,z.val_lt⟩, (inv_lower_mem q n k c (e.trans (mul_comm ..)) _).mpr ?_⟩
    rw [Fin.val_mk,ZMod.natCast_zmod_val,div_mul_cancel₀ _ a]
  unique i j m := by
    rw [inv_lower_mem q n _ j.val rfl] at m
    apply fin_injective q
    simpa [lower] using m.symm

lemma lower_mul_w (i : Fin q.val) :
    kin q (lower q n i) * w q (n+1) =
      w q n * (GL2.upper (-(i.val : ℚ_[q])) * A q) := by
  ext <;> simp [lower,A,pow_succ,mul_comm]

end Hecke

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]
    {q : Primes} {n : ℕ} {x : X}

lemma Stable.lower (h : Stable q (flag q (n+1)) x) :
    Stable q (flag q n) (Lower q (n+1) x) := by
  cases n with
  | zero => simpa using h.sph_lower_one
  | succ n =>
    rw [Lower_succ_succ]
    exact (Hecke.lower_reps q _ n.succ_ne_zero).stable h

lemma Stable.lower_succ_succ (h : Stable q (flag q (n+1)) x) :
    Lower q (n+2) x = q.val • x := by
  rw [Lower_succ_succ]
  simp_rw [h _ (Hecke.lower_mem ..)]
  simp

lemma Stable.lower_W (h : Stable q (flag q (n+2)) x) :
    Lower q (n+2) (Wq q (n+2) • x) = Wq q (n+1) • Up q x := by
  rw [Lower_succ_succ, Hecke.Up_lifts (Hecke.lifts_fin q).neg
    (h.mono (flagOne_le_flag ..)), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Wq,Wq,← hereG_kin,← mul_smul,← mul_smul,
    ← map_mul,← map_mul,Hecke.lower_mul_w,PadicInt.coe_neg,PadicInt.coe_natCast]

lemma New.up_succ_succ (h : New q (n+2) x) : Up q x = 0 := by
  simpa [h.stable.lower_W,smul_eq_zero_iff_eq] using h.right

lemma new_succ_succ_iff (h : Stable q (flag q (n+2)) x) :
    New q (n+2) x ↔ Lower q (n+2) x = 0 ∧ Up q x = 0 :=
  ⟨fun t => ⟨t.left,t.up_succ_succ⟩, fun ⟨l,u⟩ => ⟨h,l,by simp [h.lower_W,u]⟩⟩

lemma stable_center_shift_iff {U : Subgroup (Kq q)} {z : GA}
    (m : z ∈ Subgroup.center GA) :
    Stable q U (z • x) ↔ Stable q U x := by
  unfold Stable
  simp_rw [← mul_smul, Subgroup.mem_center_iff.mp m, mul_smul,
    (MulAction.injective z).eq_iff]

lemma stable_W_iff :
    Stable q (flag q n) (Wq q n • x) ↔ Stable q (flag q n) x :=
  ⟨fun h => (stable_center_shift_iff (Wq_sq_center q n)).mp (by rw [mul_smul]; exact h.W),
   Stable.W⟩

lemma Stable.upper_lower (h : Stable q (flag q (n+2)) x) :
    Stable q (flag q (n+1)) (Up q x) :=
  stable_W_iff.mp (by rw [← h.lower_W]; exact h.W.lower)

lemma Fixed.lower {L : Level} (h : Fixed L x)
    (v : Stable q (flag q (n+1)) x) :
    Fixed (L.set q (flag q n)) (Lower q (n+1) x) :=
  fixed_set_iff.mpr ⟨v.lower, fun l ne => (h l).Lower_away _ ne⟩

lemma Fixed.upper_lower {L : Level} (h : Fixed L x)
    (v : Stable q (flag q (n+2)) x) :
    Fixed (L.set q (flag q (n+1))) (Up q x) :=
  fixed_set_iff.mpr ⟨v.upper_lower, fun l ne => (h l).Up_away ne⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
