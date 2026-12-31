module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Zeta
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Match Mathlib Dedekind zeta on Re(s)>1
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.zeta

open _root_.NumberField Filter Topology
open _root_.Ideal (absNorm)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private def coeff (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

private def val (s : ℂ) (I : Ideal (𝓞 K)) := ((absNorm I : ℂ) ^ s)⁻¹

variable {s : ℂ}

/-- Extract convergence from Mathlib's real-side asymptotic. -/
private theorem converges (hs : 1 < s.re) : Summable (LSeries.term (coeff K) s) := by
  obtain ⟨t, h, ht⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (show _ ≠ 0 by exact_mod_cast dedekindZeta_residue_ne_zero K)).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs))).exists
  apply LSeriesSummable.of_re_le_re (show (t : ℂ).re ≤ s.re from (show t < s.re from ht).le)
  exact not_not.mp fun g => (right_ne_zero_of_mul h) (tsum_eq_zero_of_not_summable g)

private theorem sum (hs : 1 < s.re) :
    HasSum (val (K := K) s) (dedekindZeta K s) := by
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  let fiber (n : ℕ) := {I : Ideal (𝓞 K) | absNorm I = n}
  have on (n) (I : fiber n) : val s I.val = ((n : ℂ) ^ s)⁻¹ := by
    rw [val, show absNorm _ = _ from I.property]
  have term (n : ℕ) : LSeries.term (coeff K) s n =
      Nat.card (fiber n) * ((n : ℂ) ^ s)⁻¹ := by
    rw [LSeries.term_def, div_eq_mul_inv]
    split
    · subst n; simp [s0]
    · rfl
  have conv : Summable (val (K := K) s) := by
    apply Summable.of_norm
    rw [summable_partition (fun _ => norm_nonneg _) (s := fiber)
      (fun I => ⟨_,rfl,fun _ h => h.symm⟩)]
    constructor
    · intro n
      have : Finite (fiber n) := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
      let := Fintype.ofFinite (fiber n)
      exact (hasSum_fintype _).summable
    · refine (converges (K := K) hs).norm.congr fun n => ?_
      simp only [term, norm_mul, Complex.norm_natCast, on, tsum_const, nsmul_eq_mul]
  suffices dedekindZeta K s = ∑' I : Ideal (𝓞 K), val s I by rw [this]; exact conv.hasSum
  rw [← (conv.hasSum.tsum_fiberwise absNorm).tsum_eq]
  change ∑' n, LSeries.term (coeff K) s n = ∑' n, ∑' I : fiber n, val s I.val
  simp_rw [term, on, tsum_const, nsmul_eq_mul]

private theorem val_mul (s) (I J : Ideal (𝓞 K)) :
    val s (I*J) = val s I * val s J := by
  simp only [val, map_mul, Nat.cast_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast (absNorm J),
    Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), mul_inv]

private def sieved (s : ℂ) (S : Finset (FinPlace K)) (I : Ideal (𝓞 K)) :=
  if ∀ v ∈ S, ¬ I ≤ v.asIdeal then val s I else 0

private theorem partial_sum (hs : 1 < s.re) (S : Finset (FinPlace K)) :
    HasSum (sieved s S)
      ((∏ v ∈ S, (1 - (v.q : ℂ) ^ (-s))) * dedekindZeta K s) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show sieved s ∅ = (val s : Ideal (𝓞 K) → ℂ) by ext; simp [sieved],
      Finset.prod_empty, one_mul]
    exact sum hs
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv, mul_assoc, sub_mul, one_mul]
    generalize hz : (_ : ℂ) * dedekindZeta K s = z at ih ⊢
    suffices h : HasSum (fun I => sieved s S I - sieved s (insert v S) I)
        ((v.q : ℂ) ^ (-s) * z) by simpa using ih.sub h
    refine ((mul_right_injective₀ v.ne_bot).hasSum_iff ?_).mp ?_
    · intro I hI
      have : ¬ I ≤ v.asIdeal := by
        intro h
        obtain ⟨_,rfl⟩ := Ideal.dvd_iff_le.mpr h
        exact hI ⟨_,rfl⟩
      simp [sieved, this]
    · rw [Complex.cpow_neg]
      convert! ih.mul_left (val s v.asIdeal) using 1
      funext I
      have e (w) (hw : w ∈ S) : ¬v.asIdeal ≤ w.asIdeal := by
        intro le
        have : v = w := IsDedekindDomain.HeightOneSpectrum.ext
          (v.isMaximal.eq_of_le w.isPrime.ne_top le)
        exact hv (this ▸ hw)
      have q : (∀ w ∈ S, ¬ v.asIdeal * I ≤ w.asIdeal) ↔ (∀ w ∈ S, ¬ I ≤ w.asIdeal) :=
        forall₂_congr fun w hw => by rw [w.isPrime.mul_le, or_iff_right (e w hw)]
      simp only [Function.comp_apply, sieved, q, Finset.forall_mem_insert,
        show v.asIdeal * I ≤ v.asIdeal from Ideal.mul_le_left, val_mul]
      split <;> simp

private theorem limit (hs : 1 < s.re) :
    Tendsto (fun S : Finset (FinPlace K) => ∑' I, sieved s S I) atTop (𝓝 1) := by
  rw [show (1 : ℂ) = ∑' I : Ideal (𝓞 K), if I = 1 then (1 : ℂ) else 0 by simp]
  refine tendsto_tsum_of_dominated_convergence (sum hs).summable.norm (fun I => ?_)
    (.of_forall fun S I => by unfold sieved; split <;> simp)
  apply tendsto_nhds_of_eventually_eq
  by_cases hi : I = 1
  · subst I
    have h (v : FinPlace K) : v.asIdeal ≠ ⊤ := v.isPrime.ne_top
    exact .of_forall fun S => by simp [sieved, h, val]
  by_cases hz : I = ⊥
  · have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
    exact .of_forall fun S => by rw [ite_eq_right hi]; simp [hz, sieved, val, s0]
  obtain ⟨P,p,h⟩ := Ideal.exists_le_maximal I (by rwa [← Ideal.one_eq_top])
  let v : FinPlace K := ⟨P, p.isPrime, (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hz) h).ne'⟩
  filter_upwards [eventually_finset_mem_atTop v] with S hS
  rw [sieved, ite_eq_right (fun g => g v hS h), ite_eq_right hi]

theorem hasProd_dedekindZeta (hs : 1 < s.re) :
    HasProd (fun v : FinPlace K ↦ (1 - (v.q : ℂ) ^ (-s))⁻¹) (dedekindZeta K s) := by
  have t := tendsto_const_nhds (x := dedekindZeta K s) |>.div (limit (K := K) hs) one_ne_zero
  rw [div_one] at t
  refine t.congr' ?_
  filter_upwards [(limit (K := K) hs).eventually_ne one_ne_zero] with S h
  simp only [Pi.div_apply]
  rw [(partial_sum hs S).tsum_eq] at h ⊢
  rw [Finset.prod_inv_distrib, div_mul_eq_div_div_swap, div_self (right_ne_zero_of_mul h), one_div]

theorem L_eq_dedekindZeta (h : (zeta K).HasContinuation) (hs : 1 < s.re) :
    (zeta K).L s = dedekindZeta K s :=
  (hasProd h hs).unique (hasProd_dedekindZeta hs)

end OAI.NumberTheory.Langlands.HeckeLFunctions.zeta
