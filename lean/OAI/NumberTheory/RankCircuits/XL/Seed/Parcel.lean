module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Poem
public import OAI.NumberTheory.RankCircuits.XL.Seed.Salve

import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane hiding I
open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm SlashAction
open scoped MatrixGroups ComplexConjugate

/-! Character twists supply individual translate identities. -/

namespace Echo
variable {p : Nat.Primes} (E : Echo)

private lemma detect (v : (ZMod p)ˣ → ℍ → ℂ)
    (h : ∀ χ : DirichletCharacter ℂ p, (∑ x, χ x.val • v x) = 0) (y) :
    v y = 0 := by
  have e : (∑ χ : DirichletCharacter ℂ p, χ y.val⁻¹ • ∑ x, χ x.val • v x) = 0 := by
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [h,smul_zero]
  simp_rw [Finset.smul_sum,smul_smul] at e
  rw [Finset.sum_comm] at e
  simp_rw [← Finset.sum_smul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ y.isUnit] at e
  have t : (p.val.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr p.prop.pos).ne'
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _),ite_eq_left rfl] at e
  · exact (smul_eq_zero.mp e).resolve_left t
  · intro x _ ne
    rw [ite_eq_right (fun g ↦ ne (Units.ext g.symm)),zero_smul]

private lemma bar_twist (χ : DirichletCharacter ℂ p) :
    twist (scarf χ⁻¹) E.bar = (twist (scarf χ) E).bar := by
  have f (x) : χ⁻¹ x = conj (χ x) := by
    rcases eq_or_ne x 0 with rfl|ne
    · rw [MulChar.map_nonunit χ⁻¹ not_isUnit_zero,MulChar.map_nonunit χ not_isUnit_zero,map_zero]
    have n := (char_spark χ (isUnit_iff_ne_zero.mpr ne)).norm
    rw [MulChar.inv_apply']
    apply mul_left_cancel₀ ((isUnit_iff_ne_zero.mpr ne).map χ).ne_zero
    rw [← map_mul,mul_inv_cancel₀ ne,map_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,n]
    simp
  ext
  rw [twist_apply,bar_apply,bar_apply,twist_apply,map_mul,scarf_apply,scarf_apply,f]

private lemma chorus {χ : DirichletCharacter ℂ p} (ne : χ ≠ 1) :
    (∑ x : (ZMod p)ˣ, χ x.val • E.verse x.val) =
      budSum χ • (twist (scarf χ⁻¹) E).spray := by
  rw [← show (∑ x : ZMod p, χ x • E.verse x) = ∑ x : (ZMod p)ˣ, χ x.val • E.verse x.val by
    rw [sumUnits,MulChar.map_nonunit χ not_isUnit_zero,zero_smul,add_zero]]
  refine (Classic.Score.sum (fun x ↦ (E.verse_score x).smul _) _).unique_form ?_
  convert ((twist (scarf χ⁻¹) E).spray_score).smul _ using 1
  ext n
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul, mul_left_comm _ (E.coeff n)]
  rw [← Finset.mul_sum,budSum_add ne,twist_coeff,scarf_apply]
  ring

variable {C : ℚ} {μ : ℂ}

private lemma chorus_pivot (c : 0 < C) {χ : DirichletCharacter ℂ p} (ne : χ ≠ 1)
    (hs : Shunt (twist (scarf χ) E) (C*p^2) (μ * χ (lacquer p C) * (budSum χ ^ 2 / p))) :
    (∑ x : (ZMod p)ˣ, χ⁻¹ x.val • (E.verse x.val) ∣[(1:ℤ)] pivot C p) =
      (hookK C μ * χ (-lacquer p C)) • ∑ y : (ZMod p)ˣ, χ y.val • E.bar.verse y.val := by
  have pos := pos_pivot c p.prop.pos
  simp_rw [← rat_smul_slash pos]
  rw [← sum_slash,E.chorus (inv_ne_one.mpr ne),inv_inv,rat_smul_slash pos,
    hs.twirl c p.prop.pos,E.bar.chorus ne,E.bar_twist,smul_smul,smul_smul]
  congr 1
  rw [show -lacquer p C = -1 * lacquer p C by ring, map_mul,hookK,hookK]
  have nz : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  linear_combination (norm := (field_simp; ring))
    (-Complex.I * μ / Real.sqrt C * χ (lacquer p C) * budSum χ / (p:ℂ)) * budSum_mul ne

def SumSpace (p : Nat.Primes) (C : ℚ) (μ o : ℂ) :=
  ∀ u v : Equiv.Perm (ZMod p)ˣ, (∑ i, E.space C μ o (u i).val (v i).val) = 0

lemma space_split (c : 0 < C) (sum : E.SumSpace p C μ 1)
    (hs : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
      Shunt (twist (scarf χ) E) (C*p^2) (μ * χ (lacquer p C) * (budSum χ ^ 2 / p)))
    (x y : ZMod p) (rel : x * (lacquer p C * y) = -1) :
    E.space C μ 1 x y = 0 := by
  have nz := neg_ne_zero.mpr (lacquer_ne (p := p) c.ne')
  let b := Units.mk0 _ nz
  let v : Equiv.Perm (ZMod p)ˣ := (Equiv.inv _).trans (Equiv.mulLeft b⁻¹)
  have prod (i : (ZMod p)ˣ) : -lacquer p C * (v i).val = i.val⁻¹ := by
    change b.val * (b⁻¹ * i⁻¹).val = _
    rw [← Units.val_mul,mul_inv_cancel_left,Units.val_inv_eq_inv_val]
  have xn : x ≠ 0 := left_ne_zero_of_mul (rel.symm ▸ neg_ne_zero.mpr one_ne_zero)
  let i := Units.mk0 x xn
  rw [show y = (v i).val by
    apply mul_left_cancel₀ nz
    rw [prod]
    exact eq_inv_of_mul_eq_one_right (by change x * _ = _; linear_combination -rel)]
  refine detect (fun j ↦ E.space C μ 1 j.val (v j).val) (fun χ ↦ ?_) i
  obtain ⟨χ,rfl⟩ : ∃ ψ : DirichletCharacter ℂ p, χ = ψ⁻¹ := ⟨_,(inv_inv _).symm⟩
  rcases eq_or_ne χ 1 with rfl|ne
  · simp_rw [inv_one,MulChar.one_apply_coe,one_smul]
    exact sum (Equiv.refl _) v
  simp only [space,mul_one,smul_sub]
  rw [Finset.sum_sub_distrib,sub_eq_zero,E.chorus_pivot c ne (hs χ ne),
    ← Equiv.sum_comp v (fun y ↦ χ y.val • E.bar.verse y.val),Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [smul_smul,smul_smul,mul_assoc,← map_mul,prod,MulChar.inv_apply',mul_comm]
