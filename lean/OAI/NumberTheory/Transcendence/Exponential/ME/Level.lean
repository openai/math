module

public import OAI.NumberTheory.Transcendence.Exponential.ME.QOver
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-! # Level one forms with coefficients in a subring

Give the structure theorem over any subring R of ℂ: if the q-expansion
has coefficients in R, the form is a linear combination over R of
monomials in E₄, E₆ (exponent 0 or 1), and the discriminant.
Use Mathlib's level-one theory, and integrality of Δ from QOver.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

/-- Linear combination of monomials of weight w. -/
inductive LevelPoly (R : Subring ℂ) (w : ℤ) : (ℍ → ℂ) → Prop
| zero : LevelPoly R w 0
| add {f g : ℍ → ℂ} (hf : LevelPoly R w f) (hg : LevelPoly R w g) :
    LevelPoly R w (f + g)
| term (a b c : ℕ) (hb : b ≤ 1) (hw : w = 4 * a + 6 * b + 12 * c)
    (t : ℂ) (ht : t ∈ R) : LevelPoly R w
      (fun z => t * E₄ z ^ a * E₆ z ^ b * discriminant z ^ c)

variable {R : Subring ℂ} {w : ℤ}

lemma LevelPoly.raise {f : ℍ → ℂ} (hf : LevelPoly R (w - 12) f) :
    LevelPoly R w (discriminant * f) := by
  induction hf with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
  | term a b c hb hw t ht =>
    convert LevelPoly.term (w := w) a b (c+1) hb (by omega) t ht using 1
    ext
    simp only [Pi.mul_apply, pow_succ]
    ring

open PowerSeries

private lemma divide (a b : PowerSeries ℂ)
    (h0 : a.coeff 0 = 0) (h1 : a.coeff 1 = 1)
    (ha : ∀ n, a.coeff n ∈ R) (hab : ∀ n, (a*b).coeff n ∈ R)
    (n : ℕ) : b.coeff n ∈ R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm : (1, n) ∈ Finset.antidiagonal (1+n) := Finset.mem_antidiagonal.mpr rfl
    specialize hab (1+n)
    rw [coeff_mul, ← Finset.sum_erase_add _ _ hm] at hab
    dsimp only at hab
    rw [h1, one_mul] at hab
    have hh {x y : ℂ} (h : x + y ∈ R) (hx : x ∈ R) : y ∈ R := by simpa using R.sub_mem h hx
    apply hh hab
    refine R.sum_mem ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨hne, he⟩ := Finset.mem_erase.mp hij
    have : i + j = 1 + n := Finset.mem_antidiagonal.mp he
    cases i with
    | zero => simp only [h0, zero_mul]; exact R.zero_mem
    | succ i =>
      simp only [Ne, Prod.mk.injEq] at hne
      exact R.mul_mem (ha _) (ih j (by omega))

private lemma divide_delta (F : ModularForm 𝒮ℒ w)
    (h0 : (qExpansion 1 F).coeff 0 = 0) (hF : QOver R F) :
    QOver R (CuspForm.discriminantEquiv (toCuspForm F h0)) := by
  rw [QOver.iff_coeff]
  rw [QOver.iff_coeff, qExpansion_eq_qExpansion_discriminant_mul F h0] at hF
  refine divide _ _ (CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL) discriminant_qExpansion_coeff_one ?_ hF
  exact (QOver.iff_coeff (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).mp (QOver.discr R)

private lemma decompose_weight (F : ModularForm 𝒮ℒ w) (hF : F ≠ 0) :
    ∃ a b : ℕ, b ≤ 1 ∧ w = a * 4 + b * 6 := by
  have hw : 0 ≤ w := by
    by_contra! hw
    exact hF (rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero hw) F)
  have hne : w ≠ 2 := by
    rintro rfl
    exact hF (rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero F)
  rcases Int.even_or_odd w with ⟨u, hu⟩|ho
  · by_cases h : w % 4 = 0
    · exact ⟨(w/4).toNat, 0, by omega⟩
    · exact ⟨((w-6)/4).toNat, 1, by omega⟩
  · exact (hF (levelOne_odd_weight_eq_zero ho F)).elim

private lemma lead_form (a b : ℕ) (hb : b ≤ 1) (hw : w = a * 4 + b * 6)
    (t : ℂ) (ht : t ∈ R) :
    ∃ G : ModularForm 𝒮ℒ w, LevelPoly R w G ∧ QOver R G ∧ (qExpansion 1 G).coeff 0 = t := by
  subst w
  refine ⟨t • ((E₄.pow a).mul (E₆.pow b)), ?_, ?_, ?_⟩
  · rw [FunLike.coe_smul, coe_mul, coe_pow, coe_pow]
    convert LevelPoly.term (w := a * 4 + b * 6) a b 0 hb (by omega) t ht using 1
    ext z
    change t * (E₄ z ^ a * E₆ z ^ b) = _
    ring
  · rw [FunLike.coe_smul, coe_mul, coe_pow, coe_pow]
    exact (((QOver.eisen4 R).pow a).mul ((QOver.eisen6 R).pow b)).smul ht
  · rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
      ← coeff_zero_eq_constantCoeff, qexp_E4, qexp_E6]
    simp [eisCoeff]

theorem level_poly (F : ModularForm 𝒮ℒ w) (hF : QOver R F) : LevelPoly R w F := by
  induction hn : (w + 1).toNat using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h : F = 0
    · rw [h]; exact .zero
    obtain ⟨a, b, hb, hw⟩ := decompose_weight F h
    obtain ⟨G, hPG, hG, hg⟩ := lead_form a b hb hw _ ((QOver.iff_coeff F).mp hF 0)
    have hz : (qExpansion 1 ⇑(F - G)).coeff 0 = 0 := by
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        map_sub, hg, sub_self]
    have hdiv := divide_delta (F - G) hz (hF.sub hG)
    have hd := ih (w - 12 + 1).toNat (by omega) _ hdiv rfl
    have hp : LevelPoly R w (⇑F - ⇑G) := by
      change LevelPoly R w ⇑(toCuspForm (F - G) hz)
      rw [← discriminant_mul_discriminantEquiv]
      exact hd.raise
    simpa using hp.add hPG

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
