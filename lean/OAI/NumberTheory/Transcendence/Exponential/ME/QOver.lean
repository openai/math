module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Order
public import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-! # q-expansions over a subring

`QOver R f` means f (not necessarily modular) on ℍ admits a convergent
level-one q-expansion over R. For modular forms we give both directions
relating this to Mathlib's q-expansion. We also show the discriminant
has integer coefficients, by elementary congruences in its formula
in terms of E₄ and E₆.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

/-- Admitting a q-expansion over R. -/
def QOver (R : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, (∀ n, a n ∈ R) ∧
    ∀ z : ℍ, HasSum (fun n => a n * qmap z ^ n) (f z)

namespace QOver

variable {R : Subring ℂ} {f g : ℍ → ℂ}

lemma iff_coeff {w : ℤ} (F : ModularForm 𝒮ℒ w) :
    QOver R F ↔ ∀ n, (qExpansion 1 F).coeff n ∈ R := by
  constructor
  · rintro ⟨a, ha, h⟩ n
    rw [← ModularFormClass.qExpansion_coeff_unique (f := F)
      one_pos one_mem_strictPeriods_SL h]
    exact ha _
  · exact fun h => ⟨_, h, sum_modular F⟩

lemma log (hf : QOver R f) : LogQ 0 f := by
  obtain ⟨_, _, h⟩ := hf
  exact LogQ.of_inQ (inQ_ofHasSum h)

private lemma const_sum (c : ℂ) (z : ℍ) :
    HasSum (fun n : ℕ => (if n = 0 then c else 0) * qmap z ^ n) c := by
  simpa using hasSum_single (f := fun n : ℕ => (if n = 0 then c else 0) * qmap z ^ n)
    0 (by simp +contextual)

lemma const {c : ℂ} (hc : c ∈ R) : QOver R (fun _ => c) :=
  ⟨_, (fun _ => by split; exact hc; exact R.zero_mem), const_sum c⟩

lemma add (hf : QOver R f) (hg : QOver R g) : QOver R (f + g) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hg
  refine ⟨fun n => a n + b n, (fun n => R.add_mem (ha n) (hb n)), fun z => ?_⟩
  simp_rw [add_mul]
  exact (h z).add (h' z)

lemma mul (hf : QOver R f) (hg : QOver R g) : QOver R (f * g) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hg
  refine ⟨fun n => ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2,
    (fun _ => R.sum_mem fun _ _ => R.mul_mem (ha _) (hb _)), fun z => ?_⟩
  have hs := (h z).summable.norm
  have hs' := (h' z).summable.norm
  rw [Pi.mul_apply, ← (h z).tsum_eq, ← (h' z).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs']
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs').of_norm.hasSum.congr_fun
    (fun n => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

lemma smul {c : ℂ} (hc : c ∈ R) (hf : QOver R f) : QOver R (c • f) :=
  (const hc).mul hf

lemma sub (hf : QOver R f) (hg : QOver R g) : QOver R (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ]
  exact hf.add (hg.smul (R.neg_mem R.one_mem))

lemma pow (hf : QOver R f) (n : ℕ) : QOver R (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const R.one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ) (h : ∀ i, QOver R (f i)) :
    QOver R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const R.zero_mem
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable (R)

lemma eisen2 : QOver R E2 := ⟨_, (fun _ => intCast_mem R _), sum_E2⟩
lemma eisen4 : QOver R E₄ := ⟨_, (fun _ => intCast_mem R _), sum_E4⟩
lemma eisen6 : QOver R E₆ := ⟨_, (fun _ => intCast_mem R _), sum_E6⟩

open ArithmeticFunction

private lemma sum_sigma (p : ℕ) (c : ℤ) (hc : c ≠ 0) (z : ℍ) (E : ℂ)
    (h : HasSum (fun n => (eisCoeff p c n : ℂ) * qmap z ^ n) E) :
    HasSum (fun n => (sigma p n : ℂ) * qmap z ^ n) ((E - 1) / c) := by
  refine ((h.sub (const_sum 1 z)).div_const (c : ℂ)).congr_fun fun n => ?_
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  by_cases hn : n = 0
  · simp [hn, eisCoeff]
  · simp [hn, eisCoeff, mul_assoc, hc']

private lemma sigma_div (n : ℕ) : 12 ∣ 5 * sigma 3 n + 7 * sigma 5 n := by
  rw [sigma_apply, sigma_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => Nat.modEq_zero_iff_dvd.mp ?_
  have h := (Nat.mod_modEq d 12).symm
  refine (((h.pow 3).mul_left 5).add ((h.pow 5).mul_left 7)).trans ?_
  exact (by decide : ∀ i : Fin 12, 5 * (i : ℕ)^3 + 7 * (i : ℕ)^5 ≡ 0 [MOD 12])
    ⟨d % 12, Nat.mod_lt _ (by decide)⟩

/-- The normalized discriminant has integral q-expansion. -/
lemma discr : QOver R discriminant := by
  let a (z : ℍ) := (E₄ z - 1) / 240
  let b (z : ℍ) := (E₆ z - 1) / (-504)
  let c (z : ℍ) := (5 * a z + 7 * b z) / 12
  have ha (z : ℍ) : HasSum (fun n => (sigma 3 n : ℂ) * qmap z ^ n) (a z) := by
    simpa using sum_sigma _ _ (by decide : (240 : ℤ) ≠ 0) z _ (sum_E4 z)
  have hb (z : ℍ) : HasSum (fun n => (sigma 5 n : ℂ) * qmap z ^ n) (b z) := by
    simpa using sum_sigma _ _ (by decide : (-504 : ℤ) ≠ 0) z _ (sum_E6 z)

  have hqa : QOver R a := ⟨_, (fun _ => natCast_mem _ _), ha⟩
  have hqb : QOver R b := ⟨_, (fun _ => natCast_mem _ _), hb⟩
  have hqc : QOver R c := by
    choose k hk using sigma_div
    refine ⟨fun n => k n, (fun _ => natCast_mem _ _), fun z => ?_⟩
    refine ((((ha z).mul_left 5).add ((hb z).mul_left 7)).div_const 12).congr_fun fun n => ?_
    have h : 5 * (sigma 3 n : ℂ) + 7 * (sigma 5 n : ℂ) = 12 * k n := by exact_mod_cast hk n
    simp only [← mul_assoc, ← add_mul, h]
    ring
  have he : discriminant =
      c + (100 : ℂ) • a ^ 2 + (8000 : ℂ) • a ^ 3 - (147 : ℂ) • b ^ 2 := by
    ext z
    simp only [discriminant_eq_E₄_cube_sub_E₆_sq, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.pow_apply, smul_eq_mul, c, a, b]
    ring
  rw [he]
  refine ((hqc.add ((hqa.pow 2).smul ?_)).add ((hqa.pow 3).smul ?_)).sub
    ((hqb.pow 2).smul ?_)
  all_goals exact ofNat_mem _ _

end QOver
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
