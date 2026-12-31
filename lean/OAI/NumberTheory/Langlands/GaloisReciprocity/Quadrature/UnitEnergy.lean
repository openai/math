module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Sampler
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Harmonic

/-!
# Unit energy

Summing a character over primitive roots of order n gives something
of size at most 1 by Möbius inversion (Ramanujan sum). We prove directly
a weaker bound √n sufficient here. Parseval: on powers 0 through n-1,
total squared norm is φ(n)*n. On φ(n) of these powers the value is
that wanted.

Basic energy identity is shared with the Fejer majorant.
-/

@[expose] public section

noncomputable section

open Function Filter Finset
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature

def horizontal (z : Circle) : ℝ := (z:ℂ).re

theorem horiz_inv (z) : horizontal z⁻¹ = horizontal z := by
  rw [horizontal,Circle.coe_inv_eq_conj,Complex.conj_re]; rfl

theorem horiz_one : horizontal 1 = 1 := rfl

section
variable {I : Type} [Fintype I]

def energy (w : I → Circle) : ℝ := ‖∑ i, (w i : ℂ)‖^2

theorem energy_nonneg (w : I → Circle) : 0 ≤ energy w := sq_nonneg _

theorem energy_eq (w : I → Circle) :
    energy w = ∑ i, ∑ j, horizontal (w i / w j) := by
  have id (x : ℂ) : ‖x‖^2 = (x * conj x).re := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [energy,id,map_sum,sum_mul_sum]
  simp_rw [horizontal,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,Complex.re_sum]

theorem energy_ge (w : I → Circle) : (∑ i, horizontal (w i))^2 ≤ energy w := by
  rw [energy,← sq_abs]
  unfold horizontal
  rw [← Complex.re_sum]
  gcongr
  exact Complex.abs_re_le_norm _

end

namespace UnitEnergy

open Sampler Real
variable {z : Circle} {n : ℕ}

private theorem cancel (ne : z ≠ 1) (h : z^n = 1) :
    ∑ k ∈ range n, horizontal (z^k) = 0 := by
  have : (z:ℂ) ≠ 1 := fun e => ne (Subtype.ext e)
  simp_rw [horizontal,Circle.coe_pow]
  rw [← Complex.re_sum,geom_sum_eq this,← Circle.coe_pow,h]
  simp

/-- DFT Parseval for 0-1 weights. -/
theorem parseval {I : Type} [Fintype I] (w : I → Circle)
    (inj : Injective w) (pow : ∀ i, w i ^ n = 1) :
    ∑ k ∈ range n, energy (fun i => w i ^ k) = Fintype.card I * (n : ℝ) := by
  simp_rw [energy_eq,← div_pow]
  rw [sum_comm]
  refine Eq.trans (b := ∑ _ : I, (n:ℝ)) (sum_congr rfl (fun i _ => ?_)) (by simp)
  rw [sum_comm,sum_eq_single i]
  · simp [horiz_one]
  · intro j _ ne
    exact cancel (div_ne_one.mpr (inj.ne ne.symm)) (by rw [div_pow,pow,pow,div_self'])
  · simp

variable [NeZero n]

theorem unitary (o : orderOf z = n) : energy (root (n := n) z) ≤ n := by
  let g (k : ℕ) := energy (fun i : UnitsAt n => (root z i)^k)
  have swap (u : UnitsAt n) : g (index u) = energy (root (n := n) z) := by
    unfold g energy
    congr 2
    exact Fintype.sum_equiv (Equiv.mulRight u) _ _
      (fun i => congrArg (fun z : Circle => (z:ℂ)) (root_mul o i u).symm)

  have sub : (univ : Finset (UnitsAt n)).image index ⊆ range n := by
    intro k hk
    obtain ⟨u,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (index_lt u)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (UnitsAt n))
  calc
    _ = ∑ k ∈ (univ : Finset (UnitsAt n)).image index, g k := by
      rw [sum_image idx_inj.injOn]
      simp [swap]
    _ ≤ ∑ k ∈ range n, g k :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => energy_nonneg _)
    _ = _ := parseval _ (inject o) (fun i => by
      rw [← orderOf_dvd_iff_pow_eq_one,order o])

theorem average (o : orderOf z = n) :
    𝔼 u : UnitsAt n, horizontal (root z u) ≤ √n / n.totient := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card_units_eq_totient]
  gcongr
  exact le_sqrt_of_sq_le ((energy_ge _).trans (unitary o))


theorem tail {t : ℝ} (ht : 0 < t) (large : t^4 ≤ n) :
    √n / n.totient ≤ 16 / t := by
  have np := NeZero.pos n
  let x := √(√n)
  have xp : 0 < x := by unfold x; positivity
  have sq : x^2 = √n := sq_sqrt (by positivity)
  have fourth : x^4 = n := by rw [show 4 = 2 * 2 from rfl,pow_mul,sq,sq_sqrt (by positivity)]
  have tx : t ≤ x := by
    by_contra! h
    exact large.not_gt (by rw [← fourth]; gcongr)
  have lg : log n ≤ 4 * (x - 1) := by
    rw [← fourth,Real.log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos xp]
  calc
    _ = ((n:ℝ) / n.totient) / (x^2) := by
      rw [← sq, ← fourth]
      field_simp
    _ ≤ (16*x)/(x^2) := by
      gcongr; linarith [Harmonic.totient np]
    _ = 16 / x := by field_simp
    _ ≤ _ := by gcongr

end UnitEnergy

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
