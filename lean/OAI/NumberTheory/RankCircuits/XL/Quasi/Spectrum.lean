module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Gleam
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Lantern

/-!
# Fourier expansions of gleams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane PowerSeries CongruenceSubgroup ModularForm
open scoped MatrixGroups Manifold

variable {N : ℕ} [NeZero N] {s : ZMod N}

local notation "ζ" => ZMod.stdAddChar

def matchesN (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n:ℤ)) n) ×ˢ Finset.Icc (-(n:ℤ)) n).filter
    fun p => 0 < n ∧ p.1 * p.2 = n

private lemma mem_matchesN (n : ℕ) (p) :
    p ∈ matchesN n ↔ 0 < n ∧ p.1 * p.2 = n := by
  rw [matchesN, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨And.right, fun ⟨hn,h⟩ => ⟨?_,hn,h⟩⟩
  have a := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right p.1 p.2) (by omega)
  have b := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_left p.2 p.1) (by omega)
  omega

private lemma matchesN_zero : matchesN 0 = ∅ := by ext p; simp [mem_matchesN]

def spectrum (s b : ZMod N) (i : ℕ) : PowerSeries ℂ :=
  C (floorGlow s i) + mk (fun n => ∑ p ∈ matchesN n, spark s b i p)

lemma shows_gleam (hs : s ≠ 0) (b) (i) :
    Shows 1 (spectrum s b i) (gleam s b i) := by
  intro τ
  have h := (spark_sum hs b i τ).tsum_fiberwise degreeSpark
  rw [show gleam s b i τ = floorGlow s i + (gleam s b i τ - floorGlow s i) by ring]
  refine ((hasSum_single (0:ℕ) (f := fun n => if n=0 then floorGlow s i else 0)
    (fun n hn => ite_eq_right hn)).add h).congr_fun ?_
  intro n
  rw [spectrum, map_add, add_mul, coeff_C, coeff_mk]
  congr 1
  · cases n <;> simp
  rw [tsum_subtype _ (fun p => spark s b i p * OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ ^ degreeSpark p), Finset.sum_mul, tsum_eq_sum (s := matchesN n)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have e : degreeSpark p = n := by simp [degreeSpark, ((mem_matchesN _ _).mp hp).2]
    rw [Set.indicator_of_mem (show p ∈ degreeSpark ⁻¹' {n} from e), e]
    simp [Function.Periodic.qParam, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex, OAI.NumberTheory.Transcendence.tatePeriod]
  · intro p hp
    unfold Set.indicator
    split
    · rename_i e
      change degreeSpark p = n at e
      rw [degreeSpark] at e
      dsimp
      rw [spark, ite_eq_right, zero_mul]
      rintro ⟨pos,_⟩
      exact hp ((mem_matchesN _ _).mpr (by omega))
    · rfl

lemma moderate_gleam (hs : s ≠ 0) (b) (i) : Moderate (gleam s b i) := by
  suffices bd : ∀ n, ‖coeff n (spectrum s b i)‖ ≤ ((n:ℝ)+2)^(4+i) by
    obtain ⟨f,e,m⟩ := Moderate.expansion _ _ bd
    rwa [(shows_gleam hs b i).unique e]
  intro n
  rw [spectrum, map_add, coeff_C, coeff_mk]
  by_cases hz : n=0
  · subst n
    simp only [↓reduceIte, matchesN_zero, Finset.sum_empty, add_zero, Nat.cast_zero,
      zero_add, floorGlow]
    split
    · refine (norm_sub_le ..).trans ?_
      have t : (s.val : ℝ) / N ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (ZMod.val_lt s).le) (by positivity)
      rw [norm_div, norm_one, Complex.norm_ofNat, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact (show 1/2 + (s.val : ℝ)/N ≤ 2 by linarith).trans
        (le_self_pow₀ (n:=4+i) (by norm_num) (by omega))
    · rw [norm_zero]; positivity
  rw [ite_eq_right hz, zero_add]
  refine (norm_sum_le_of_le (n := fun _ => ((n:ℝ)+2)^i) _ ?_).trans ?_
  · intro p hp
    have ⟨_,e⟩ := (mem_matchesN _ _).mp hp
    have a := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right p.1 p.2) (by omega)
    rw [spark]
    split
    · rw [norm_mul, AddChar.norm_apply, mul_one, norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (by positivity) ?_).trans
        (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      · rw [Complex.norm_intCast]
        exact_mod_cast show |Int.sign p.1| ≤ 1 by
          rcases lt_or_gt_of_ne (show p.1 ≠ 0 by intro h; rw [h, zero_mul] at e; omega) with h|h
          · simp [Int.sign_eq_neg_one_of_neg h]
          · simp [Int.sign_eq_one_of_pos h]
      · rw [Complex.norm_intCast]
        exact_mod_cast show |p.1| ≤ (n:ℤ)+2 by rw [abs_le]; omega
    · rw [norm_zero]; positivity
  · rw [Finset.sum_const, nsmul_eq_mul, pow_add]
    gcongr
    norm_cast
    unfold matchesN
    refine (Finset.card_filter_le ..).trans ?_
    rw [Finset.card_product, Int.card_Icc, show ((n:ℤ)+1 - -n).toNat = n+n+1 by omega,
      show (n+2)^4 = (n+2)^2 * (n+2)^2 by ring]
    gcongr <;> nlinarith

lemma seed_coeff (s : ZMod N) (n : ℕ) :
    ∃ z : ℤ, 2*(coeff n ((-(N:ℂ)) • spectrum s 0 0) - if n = 0 then (s.val:ℂ) else 0)
      = (N:ℂ) * z := by
  rw [spectrum, map_smul, smul_eq_mul, map_add, coeff_C, coeff_mk, floorGlow, ite_eq_left rfl]
  by_cases h : n = 0
  · refine ⟨-1, ?_⟩
    subst n
    rw [matchesN_zero, Finset.sum_empty, add_zero, ite_eq_left rfl, ite_eq_left rfl]
    push_cast
    have : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp; ring
  · let f (p : ℤ × ℤ) := if 0 < p.1*p.2 ∧ (p.2 : ZMod N) = s then Int.sign p.1 else 0
    have sf (p) : spark s 0 0 p = f p := by simp [spark, f, AddChar.map_zero_eq_one]
    refine ⟨-2 * ∑ p ∈ matchesN n, f p, ?_⟩
    rw [ite_eq_right h, ite_eq_right h]
    simp_rw [sf]
    push_cast
    ring

def wick (r b : ZMod N) := ζ (b * -r)/N

private lemma wick_ζ (r a : ZMod N) :
    ∑ b, wick r b * ζ (a*b) = if a = r then 1 else 0 := by
  have per b : wick r b * ζ (a*b) = ζ (b*(a-r))/N := by
    rw [wick, div_mul_eq_mul_div, ← AddChar.map_add_eq_mul,
      show b * -r + a*b = b*(a-r) by ring]
  simp_rw [per]
  rw [← Finset.sum_div, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    ZMod.card]
  simp only [sub_eq_zero]
  have : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  split <;> simp [this]

open Analytic

lemma torch_spectrum (s r : ZMod N) (hr : r ≠ 0) (i) :
    torch N r s i 0 = ∑ b, wick r b • (spectrum s b i - spectrum s 0 i) := by
  have m : ∑ b, wick r b = 0 := by
    simpa [Ne.symm hr, AddChar.map_zero_eq_one] using wick_ζ r 0
  simp only [spectrum, add_sub_add_left_eq_sub, smul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, m, zero_smul, sub_zero]
  ext n
  rw [coeff_torch, map_sum]
  simp only [map_smul, coeff_mk, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, finsum_eq_sum_of_support_subset (s := matchesN n)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have ⟨hn,he⟩ := (mem_matchesN _ _).mp hp
    by_cases e : (p.2 : ZMod N) = s
    · simp only [torchTerm, hn, he, e, true_and, and_true, pow_zero, mul_one, spark]
      simp_rw [ite_eq_left (show 0 < (n:ℤ) by omega),
        mul_left_comm (wick r _) ((Int.sign p.1:ℂ)*_)]
      rw [← Finset.mul_sum, wick_ζ]
      split <;> simp
    · simp [torchTerm, spark, e]
  · intro p hp
    rw [Function.mem_support, torchTerm] at hp
    rw [Finset.mem_coe, mem_matchesN]
    split at hp <;> simp_all

end OAI.NumberTheory.RankCircuits.XL.Quasi
