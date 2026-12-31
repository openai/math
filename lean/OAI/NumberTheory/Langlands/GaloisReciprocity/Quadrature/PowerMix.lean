module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.UnitEnergy

/-!
# Power mixing

When ratio has large or infinite order, low nonzero frequencies
average small as progression in sampler gets long.
-/

@[expose] public section

noncomputable section

open Function Filter Finset
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


def Mixed {I : Type} [Fintype I] (w : I → Circle) (T : ℕ) : Prop :=
  ∀ m ∈ Set.Ioo 0 T, 𝔼 i, horizontal ((w i)^m) ≤ 16 / T

namespace PowerMix
open Sampler

variable {z : Circle} {L T : ℕ} [NeZero L]

private theorem geo (ne : z ≠ 1) (w : Circle) (n : ℕ) :
    ∑ i : Fin n, horizontal (w * z ^ i.val) ≤ 2 / ‖(z:ℂ) - 1‖ := by
  have : (z:ℂ) ≠ 1 := fun h => ne (Subtype.ext h)
  rw [Fin.sum_univ_eq_sum_range (fun i => horizontal (w*z^i))]
  simp_rw [horizontal,Circle.coe_mul,Circle.coe_pow]
  rw [← Complex.re_sum,← mul_sum,geom_sum_eq this]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,Circle.norm_coe,one_mul,norm_div]
  gcongr
  exact (norm_sub_le _ _).trans (by simp; norm_num)

theorem progression (ne : z^L ≠ 1) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R in atTop, 𝔼 p : Tickets L R, horizontal (z ^ step p) ≤ a := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 / ‖((z^L : Circle):ℂ) - 1‖)/a)
  filter_upwards [eventually_ge_atTop N] with R le
  rw [split]
  apply expect_le univ_nonempty
  intro u _
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_le_iff₀' (by positivity)]

  have rwstep (i : Fin (R+1)) : z ^ step (u,i) =
      z ^ (index u + L) * (z ^ L)^i.val := by
    rw [← pow_mul,← pow_add]
    congr 1
    change index u + L * (i.val+1) = _
    ring
  simp_rw [rwstep]
  refine (geo ne _ _).trans (((div_lt_iff₀ ha).mp hN).le.trans ?_)
  gcongr; omega

theorem infinite (o : orderOf z = 0) (L T : ℕ) [NeZero L] :
    ∀ᶠ R in atTop, Mixed (fun p : Tickets L R => z ^ step p) T := by
  unfold Mixed
  rw [eventually_all_finite (Set.finite_Ioo _ _)]
  rintro m ⟨mp,mt⟩
  simp_rw [← pow_mul, mul_comm _ m, pow_mul]
  have ne : (z^m)^L ≠ 1 := by
    rw [← pow_mul,Ne,← orderOf_dvd_iff_pow_eq_one,o,zero_dvd_iff]
    exact mul_ne_zero mp.ne' (NeZero.ne _)
  have := mp.trans mt
  exact progression ne (by positivity)

theorem large (o : orderOf z ∣ L) (big : T^5 ≤ orderOf z) (R) :
    Mixed (fun p : Tickets L R => z ^ step p) T := by
  rintro m ⟨mp,mt⟩
  simp_rw [← pow_mul, mul_comm _ m, pow_mul]
  have tp := mp.trans mt
  have d := (orderOf_pow_dvd m).trans o
  have : NeZero (orderOf (z^m)) := ⟨(Nat.pos_of_dvd_of_pos d (NeZero.pos _)).ne'⟩
  rw [Sampler.finite rfl d]
  refine (UnitEnergy.average rfl).trans (UnitEnergy.tail (by positivity) ?_)
  norm_cast
  rw [orderOf_pow' z mp.ne',Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right _ mp)]
  rw [pow_succ] at big
  exact (Nat.mul_le_mul_left _ ((Nat.gcd_le_right _ mp).trans mt.le)).trans big

end PowerMix

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
