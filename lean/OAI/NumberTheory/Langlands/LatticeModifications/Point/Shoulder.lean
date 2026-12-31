module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Larder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Real Filter Topology Wall

variable {r ε : ℝ}

public lemma cuspy_top : Tendsto cuspy atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num))

private lemma shrink (hr : 0 < r) (k : ℕ) :
    Tendsto (fun x => x^k * cuspy x ^ (-r)) atTop (𝓝 0) := by
  have s := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k:ℝ) / 0.03) r hr).comp
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.03))
  refine s.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  simp only [Function.comp_apply,cuspy,Rates.pot]
  rw [← Real.rpow_mul hx,mul_div_cancel₀ _ (by norm_num), Real.rpow_natCast,
    ← Real.exp_mul,mul_comm (-r)]

variable {R : Roster} {S : Shape R} {A : Ordnance S}

public lemma Pantry.Good.eventually_wells {p : Pantry A}
    (g : p.Good) (b : Buffet) (β : ℕ) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ U, p.Pools U x r → p.Wells U (b.year β x).τ ε := by
  let k := (β*(2*b.n+6))*S.dim
  let c := p.σ * p.r.damage * p.r.length
  have est : ∀ᶠ x in atTop, x^k * (c * cuspy x ^ (-r)) ≤ ε := by
    filter_upwards [((shrink hr k).const_mul c).eventually
      (ge_mem_nhds (by simpa using he))] with x h
    rw [mul_left_comm]
    exact h
  filter_upwards [est,eventually_gt_atTop 0] with x e hx U h
  have τ : (b.year β x).τ ^ S.dim = (x^k)⁻¹ := by
    rw [Buffet.τ,inv_pow,inv_pow,pow_mul,pow_mul]
    rfl
  refine ⟨h.good,?_⟩
  rw [τ]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.paid i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left sum g.works.damage.le) g.σ_nonneg).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact (le_inv_mul_iff₀ (pow_pos hx _)).mpr e

end OAI.NumberTheory.Langlands.LatticeModifications.Point
