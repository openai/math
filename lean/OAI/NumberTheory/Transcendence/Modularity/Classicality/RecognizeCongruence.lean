module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.RecognizeAverage
import OAI.NumberTheory.Transcendence.Modularity.Classicality.RecognizeCriterion

/-!
# Finite orbit + good Euler relations force congruence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular CongruenceSubgroup Filter Matrix ModularGroup
open scoped MatrixGroups

namespace Classicality.Recognize

local notation "SLZ" => SL(2, ℤ)
local notation "κ" => (2 : ℤ)

variable {f : ℍ → ℂ} {a : ℕ → ℂ}

private theorem t_stab (hf : HasQ 1 f a) (t : ℤ) : T ^ t ∈ stab f := by
  apply zpow_mem
  rw [mem_stab, ← slash_qsl, ← zpow_one T, qsl_T_zpow]
  simpa using (hf.invariant_iff κ Nat.zero_lt_one).mpr (by simp)

private theorem lower_pow (n : ℕ) (t : ℤ) : lower t ^ n = lower (n*t) := by
  induction n with
  | zero => simp; exact Subtype.ext (by simp [lower_val, one_fin_two])
  | succ n ih =>
    rw [pow_succ,ih]
    exact Subtype.ext (by simp [lower_val, add_mul])

private theorem core_level (H : Subgroup SLZ) [H.Normal] [H.FiniteIndex] :
    ∃ M : ℕ, 0 < M ∧ 4 ∣ M ∧ ∀ t : ℤ, lower (M*t) ∈ H := by
  have : 0 < H.index := Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp inferInstance)
  refine ⟨4*H.index, by positivity, dvd_mul_right .., fun t => ?_⟩
  rw [← lower_pow, pow_mul]
  exact H.pow_index_mem _

private theorem factor (hf : HasQ 1 f a) (H : Subgroup SLZ) [hH : H.Normal]
    (hle : H ≤ stab f) {n M : ℕ} (hl : ∀ t : ℤ, lower (M*t) ∈ H)
    (hn : 0 < n) (he : (n : ZMod M) = 1) (b : ℤ) :
    ∃ γ ∈ H, f ∣[κ] Bmat 1 b n = (f ∣[κ] Vmat n) ∣[κ] γ := by
  obtain ⟨s,hs⟩ : (M:ℤ) ∣ 1 - n := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [he])
  let t := T^(b-s)
  have mat : Bmat 1 b n = qsl (lower (-M)) * qsl (T^s) * Vmat n * qsl (lower M) * qsl t := by
    have e : (n:ℚ) = 1 - M*s := by exact_mod_cast show (n:ℤ) = 1 - M*s by omega
    apply Units.ext
    unfold t
    rw [qsl_T_zpow, qsl_T_zpow, val_B (by positivity)]
    simp only [Units.val_mul, qsl_lower, val_U, val_V hn, mul_fin_two]
    push_cast
    rw [e]
    apply congr_two <;> ring

  refine ⟨_,hH.conj_mem' (lower M) (by simpa using hl 1) t, ?_⟩
  have h1 : lower (-M) ∈ stab f := hle (by simpa using hl (-1))
  have ht : t⁻¹ ∈ stab (f ∣[κ] Vmat n) :=
    inv_mem (t_stab (hf.slash_Vmat κ hn) _)
  rw [mat]
  simp_rw [SlashAction.slash_mul, slash_qsl]
  rw [mem_stab.mp h1, mem_stab.mp (t_stab hf s), mem_stab.mp ht]

private theorem step (fin : FiniteSlash f) (hf : HasQ 1 f a) {n M : ℕ}
    (hl : ∀ t : ℤ, lower (M*t) ∈ (stab f).normalCore)
    (hn : 0 < n) (he : (n : ZMod M) = 1)
    (c d : ℂ) (hc : c ≠ 0)
    (hr : ∀ i : ℕ, c * a i = a (n*i) + n*d*(if n ∣ i then a (i/n) else 0)) :
    Stretch (Column (stab f)) n := by
  have eu : c • f = (∑ b ∈ Finset.range n, f ∣[κ] Bmat (1:ℕ) b n) +
      d • (f ∣[κ] Vmat n) :=
    (hf.smul c).ext ((hf.sum_B κ Nat.zero_lt_one hn).add ((hf.slash_Vmat κ hn).smul d))
      (fun i => by norm_num [hr]; split <;> ring)
  obtain ⟨P,hP⟩ := average (stab f).normalCore
  let v := f ∣[κ] Vmat n
  have hv := hP v (fin.rat _)
  have bp (b : ℕ) : P (f ∣[κ] Bmat (1:ℕ) b n) = P v := by
    obtain ⟨γ,hγ,e⟩ := factor hf _ (stab f).normalCore_le hl hn he b
    rw [Nat.cast_one, ← Int.cast_natCast, e]
    exact hv.2.1 γ hγ
  have pf := congrArg P eu
  rw [map_smul, (hP f fin).1 (stab f).normalCore_le, map_add, map_sum, map_smul] at pf
  simp_rw [bp] at pf
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    ← add_smul _ d (P v)] at pf
  apply stretch _ hn
  intro γ δ e hδ
  have h : γ ∈ stab v := by
    rw [mem_stab, ← slash_qsl]
    unfold v
    rw [← SlashAction.slash_mul, e, SlashAction.slash_mul, slash_qsl, mem_stab.mp hδ]
  rw [mem_stab]
  apply smul_right_injective _ hc
  beta_reduce
  rw [← SL_smul_slash,pf,SL_smul_slash,mem_stab.mp (hv.2.2 γ h)]

theorem congruence (fin : FiniteSlash f) (hf : HasQ 1 f a)
    {t d} (hr : Recurs a t d) (hu : ∀ᶠ l in cofinite, d l ≠ 0) :
    ∃ M : ℕ, NeZero M ∧ InvAt κ (Gamma1 M) f := by
  have := fin.finiteIndex
  obtain ⟨M,hM,h4,hl⟩ := core_level (stab f).normalCore
  suffices Gamma1 M ≤ stab f from ⟨M,⟨hM.ne'⟩,fun _ h => mem_stab.mp (this h)⟩
  apply gamma_le hM h4 _ (t_stab hf) (fun t => (stab f).normalCore_le (hl t))
  filter_upwards [hr,hu] with l r u e
  by_cases nz : t l ≠ 0
  · exact (step fin hf hl l.property.pos e _ _ nz r).square
  apply step fin hf hl (pow_pos l.property.pos _) (by simp [e])
    (-(l.val * d l)) 0 (neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr l.property.ne_zero) u))
  intro i
  have h := r (l.val*i)
  rw [not_ne_iff.mp nz,zero_mul,ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ l.property.pos] at h
  rw [sq,mul_assoc _ _ i,mul_zero,zero_mul,add_zero,neg_mul]
  exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact h.symm)

end Classicality.Recognize
end OAI.NumberTheory.Transcendence.Modularity
