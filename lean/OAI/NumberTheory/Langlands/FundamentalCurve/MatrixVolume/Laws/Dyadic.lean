module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Secant
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Overlap
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Augment

/-! A dyadic estimate for stabilization of losses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace Laws

private def potential (V : Volume n) (a : ℝ) (D : Sq n ι) (x : ι → Mat n) (t : ℝ) :=
  V.loss a D x t - t * (V.v D - V.v (D - (2*a/t) • sqr x))

variable [Fintype ι] (L : Laws A a V) {t : ℝ}
include L

private lemma double (hd : Herm A D) (hx : Column A x) (ht : 0 < t) :
    potential V a D x (2*t) ≤ potential V a D x t := by
  have ha := L.pos
  let z := Real.sqrt (t/a)
  have hz : 0 < z := by unfold z; positivity
  have hz2 : z^2 = t/a := Real.sq_sqrt (by positivity)
  let y := z⁻¹ • x
  let E := D - sqr y
  have hy : Column A y := hx.smul _
  have he : Herm A E := hd.sub hy.sqr
  have h := L.twice (hd.augment hx a t) (.inr ()) (hy.atop z) ht
  have h₁ : augment a D x t - sqr (atop y z) = augment a E 0 0 := by
    rw [sub_atop ha.ne']
    rw [show z • y = x from smul_inv_smul₀ hz.ne' x, sub_self, hz2]
    rw [show a * (t/a) = t by field_simp, sub_self]
  rw [h₁, sub_atop ha.ne', L.delete_probe (he.sub hy.sqr)
    (Column.zero.sub (hy.smul z)), Volume.delta, Volume.delta,
    bump_probe, zero_add, L.split he ht.le, L.split he le_rfl,
    bump_probe, ← two_mul] at h
  have hy2 : sqr y = (a/t) • sqr x := by
    unfold y
    rw [sqr_smul, inv_pow, hz2, inv_div]
  have D₁ : D - (2*a/(2*t)) • sqr x = E := by
    unfold E
    rw [hy2, show 2*a/(2*t) = a/t by ring]
  have D₂ : D - (2*a/t) • sqr x = E - sqr y := by
    unfold E
    rw [hy2, sub_sub, ← add_smul, ← two_mul, mul_div_assoc]
  unfold potential Volume.loss
  rw [D₁,D₂]
  linarith only [h]

private lemma lower (hd : Herm A D) (hx : Column A x) (ht : 0 < t) :
    V.R a D x - 2*a * V.R a D x ≤ potential V a D x t := by
  have hbig : Tendsto (fun k : ℕ => 2^k * t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const' ht
  refine le_of_tendsto (((L.loss_tendsto hd hx).comp hbig).sub_const _) ?_
  refine Eventually.of_forall fun k => ?_
  have h : potential V a D x (2^k*t) ≤ potential V a D x t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (L.double hd hx (by positivity)).trans ih
  refine le_trans ?_ h
  let T := 2^k*t
  have hT : 0 < T := by unfold T; positivity
  have ha := L.pos
  unfold potential
  apply sub_le_sub le_rfl
  rw [← le_div_iff₀' hT, mul_div_right_comm (2*a)]
  exact (div_le_iff₀' (by positivity : 0 < 2*a/T)).mp (L.R_backward hd hx (by positivity))

lemma loss_backward (hd : Herm A D) (hx : Column A x)
    {s : ℝ} (hs : 0 < s) (ht : 2*a/s ≤ t) :
    (1 + 2*a) * ((V.v D - V.v (D - s • sqr x))/s) -
        2*a * ((V.v (D + s • sqr x) - V.v D)/s) ≤ V.loss a D x t := by
  have ha := L.pos
  refine le_trans ?_ (L.loss_mono hd hx ht)
  have h := L.lower hd hx (by positivity : 0 < 2*a/s)
  rw [potential, show 2*a / (2*a/s) = s by field_simp, div_mul_eq_mul_div, mul_div_assoc (2*a)] at h
  linarith only [h,L.R_backward hd hx hs,mul_le_mul_of_nonneg_left (L.R_forward hd hx hs)
    (by positivity : 0 ≤ 2*a)]

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
