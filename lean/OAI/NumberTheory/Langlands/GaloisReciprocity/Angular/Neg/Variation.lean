module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Neg.Bins
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Direction

/-!
# Negative shift variation

Evaluate differences of shifts on fibers of the reported side information
(coarse bin in the activation step and mask in the replacement step).
In both cases, on a fiber and on the high-probability set of safe inputs,
variation of the shift passes through matching via a small Gaussian integer
lift; no need to write an explicit carry-prediction function on all reports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Neg

open scoped ComplexConjugate

variable {N d J r n : ℕ}

private def component (p : Packet N d) (ω : Tone d r) (γ : Fin J → ℝ)
    (l : Fin d) (j : Fin J) (i : Fin r) (x : ℂ) : ℝ :=
  ((p.α l)⁻¹ * conj (ω l i) * γ j * x).re

private lemma amount_sub (p : Packet N d) (ω : Tone d r) (γ : Fin J → ℝ)
    (w w' : W N d J) (i) :
    amount ω γ p w i - amount ω γ p w' i =
      ∑ l, ∑ j, component p ω γ l j i
        (unsigned (p.paint w l j) - unsigned (p.paint w' l j)) := by
  simp only [amount, component, mul_sub, Complex.sub_re, Finset.sum_sub_distrib]

variable {L : ℝ} [Tall L] [Huge L N] [Huge L n]
    {p q : Packet N d} (hd : (d : ℝ) ≤ Real.exp L) (hJ : (J : ℝ) ≤ Real.exp L)
    (hm : p.Match q L n)
    {ω : Tone d r} {γ : Fin J → ℝ} (hω : ω.Bounded L)
    (hγ : ∀ j, BD L (-100) (N * γ j))

include hm hω hγ

private lemma match_component (l j i)
    (w w' : W N d J) (hw' : Safe L q w') (u : GaussianInt)
    (hu : ‖(u : ℂ)‖ ≤ N * cost L (-80))
    (heu : p.paint w l j - p.paint w' l j = reduceTint N u) :
    BD L (-5) (n * (component q ω γ l j i
      (unsigned (q.paint w l j) - unsigned (q.paint w' l j)) -
      component p ω γ l j i u)) := by
  have hN := huge_pos L N
  have := huge_neZero L N
  obtain ⟨g,hg,ha,hb⟩ := hm.2.2 l
  have hg' := cost_of_exp hg
  have he : up (q.paint w l j) - up (q.paint w' l j) = g*u := by
    apply up_sub (hw' l j)
    · rw [map_mul, ← heu]
      unfold Packet.paint
      rw [hb, mul_assoc, mul_assoc, mul_sub]
    · rw [map_mul, norm_mul]
      calc
        _ ≤ cost L 1 * (N * cost L (-80)) :=
          mul_le_mul hg'.le hu (norm_nonneg _) (cost_pos ..).le
        _ ≤ _ := by
          rw [mul_left_comm, ← cost_add]
          exact mul_le_mul_of_nonneg_left (cost_le (by decide)) hN.le
  rw [← complex_up, ← complex_up, ← map_sub, he, map_mul]
  have hu' : BD L (-80) ((u : ℂ) / N) := by
    rw [BD, norm_div, Complex.norm_natCast, div_le_iff₀ hN]
    exact hu.trans (mul_comm ..).le
  have hk := ((((bd_unit_inv' L ha).neg.mul (hm.2.1.alpha_inv l)).mul (hm.1.alpha_inv l)).mul
    (hω.bd l i).conj_bd)
  refine ((((hk.mul (hγ j).ofReal).mul hu').re).relax (by decide)).imp ?_
  unfold component
  have hre (z : ℂ) : (n : ℝ) * z.re = ((n : ℂ) * z).re := by simp
  rw [← Complex.sub_re, hre]
  congr 1
  push_cast
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have := hm.1.ne l
  have := hm.2.1.ne l
  field_simp
  ring

include hd hJ

lemma vary_bin {B : BinKit N} (hb : BinFine B L)
    {w w' : W N d J} (hw' : Safe L q w') (he : bin B p w = bin B p w') (i) :
    BD L (-3) (n * ((amount ω γ q w i - amount ω γ q w' i) -
      (amount ω γ p w i - amount ω γ p w' i))) := by
  rw [amount_sub, amount_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply BD.sum_fin (i := -4) hd
  intro l
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply BD.sum_fin (i := -5) hJ
  intro j
  rw [← complex_up (p.paint w l j), ← complex_up (p.paint w' l j), ← map_sub]
  refine match_component hm hω hγ l j i w w' hw' _
    (hb.short (congrFun (congrFun he l) j)) ?_
  have := huge_neZero L N
  rw [map_sub, reduce_up, reduce_up]

variable {v v' : Fin J → ℤ}

omit [Tall L] [Huge L N] [Huge L n] hd hJ hm hω hγ in
private lemma comp_sum (i) :
    p.B ω i * (∑ j, γ j * v j) - p.B ω i * (∑ j, γ j * v' j) =
    ∑ l, ∑ j, component p ω γ l j i (v j - v' j) := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, Packet.B, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [component]
  ring

lemma vary_mask {w w' : W N d J} (hw' : Safe L q w')
    (hv : ∀ j, |(v j : ℝ)| ≤ N * cost L (-100))
    (hv' : ∀ j, |(v' j : ℝ)| ≤ N * cost L (-100))
    (he : mask p w v = mask p w' v') (i) :
    BD L (-3) (n * ((amount ω γ q w i - amount ω γ q w' i) -
      (p.B ω i * (∑ j, γ j * v j) - p.B ω i * (∑ j, γ j * v' j)))) := by
  rw [amount_sub, comp_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply BD.sum_fin (i := -4) hd
  intro l
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply BD.sum_fin (i := -5) hJ
  intro j
  have hu : ‖(((v j : GaussianInt) - v' j : GaussianInt) : ℂ)‖ ≤ N * cost L (-80) := by
    rw [map_sub, map_intCast, map_intCast]
    refine (norm_sub_le ..).trans ?_
    rw [Complex.norm_intCast, Complex.norm_intCast]
    refine (add_le_add (hv j) (hv' j)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((add_cost_le ..).trans (cost_le (by decide)))
      (Nat.cast_nonneg _)
  rw [show (v j : ℂ) - v' j = (((v j : GaussianInt) - v' j : GaussianInt) : ℂ)
    by rw [map_sub, map_intCast, map_intCast]]
  apply match_component hm hω hγ l j i w w' hw' _ hu
  have hm' := congrFun (congrFun he l) j
  simp only [mask] at hm'
  rw [Packet.paint, Packet.paint, map_sub, map_intCast, map_intCast, sub_eq_sub_iff_sub_eq_sub]
  simpa only [mul_sub, ← mul_assoc, Units.mul_inv, one_mul] using
    congrArg (fun x => (p.β l : Tint N) * x) hm'

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Neg
