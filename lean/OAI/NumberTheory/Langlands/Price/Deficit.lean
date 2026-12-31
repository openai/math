module

public import OAI.NumberTheory.Langlands.BandDef
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.Price.Mismatch
import OAI.NumberTheory.Langlands.Price.Mass
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Deficit estimate

Integrated charge on high cuts almost adds up through a filtration.
The error is controlled purely by the deficit of the mass inequality
and the total mass of the grades.
-/

namespace OAI.NumberTheory.Langlands.Price

open scoped Real
open Filter Topology

private lemma optimize {K M D V : ℝ} (k : 0 ≤ K) (d : 0 ≤ D) (m : D ≤ M)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → V ≤ K * (3 * δ * M + δ⁻¹ * D / π)) :
    V ≤ 2 * K * √(M*D) := by
  rcases d.eq_or_lt with hd|hd
  · subst D
    simp
    have t : Tendsto (fun δ : ℝ => K * (3 * δ * M)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 3 |>.mul_const M).const_mul K
    apply ge_of_tendsto t
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with δ hd
    simpa using h δ hd.1 hd.2
  have hm := hd.trans_le m
  let δ := √D / (3 * √M)
  apply (h δ (by unfold δ; positivity) (by
    unfold δ
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Real.sqrt_le_sqrt m, Real.sqrt_nonneg D])).trans
  rw [Real.sqrt_mul hm.le, mul_comm 2 K, mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ k
  rw [two_mul]
  unfold δ
  apply add_le_add
  · field_simp
    rw [Real.sq_sqrt hm.le]
  · field_simp
    rw [Real.sq_sqrt hd.le]
    nlinarith [Real.pi_gt_three]

variable {C : TriCat.{0}} {X A B : C} {m : Multiset C}

public theorem mass_layers (P : Price C) (t : C.Layers X m) :
    P.mass X ≤ (m.map P.mass).sum := by
  induction t with
  | nil z => simp [P.mass_of_isZero z]
  | step t _ h =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_comm]
    exact (P.mass_triangle t).trans (add_le_add_left h _)

namespace Capped

variable {P : Price C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : C → E} {K δ : ℝ} (H : P.Capped W K)
include H

open MeasureTheory

public lemma deficit_step (a b : ℝ) (t : C.ext A X B) (d : 0 < δ) (l : δ ≤ 1/2) :
    ‖P.bandHigh W a b A + P.bandHigh W a b B - P.bandHigh W a b X‖ ≤
      K * (3 * δ * P.mass B + δ⁻¹ * (P.mass A + P.mass B - P.mass X) / π) := by
  rw [bandHigh_eq, bandHigh_eq, bandHigh_eq, ← intervalIntegral.integral_add (H.int A) (H.int B),
    ← intervalIntegral.integral_sub ((H.int A).add (H.int B)) (H.int X)]
  obtain ⟨i, h⟩ := P.integral_mismatch H.charge H.nn H.bound t d l
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    ((setIntegral_le_integral i.norm (Eventually.of_forall fun _ => norm_nonneg _)).trans
      (h.trans (le_of_eq (by ring))))

public lemma deficit_bound (a b : ℝ) (t : C.Layers X m) (d : 0 < δ) (l : δ ≤ 1/2) :
    ‖(m.map (P.bandHigh W a b)).sum - P.bandHigh W a b X‖ ≤
      K * (3 * δ * (m.map P.mass).sum + δ⁻¹ * ((m.map P.mass).sum - P.mass X) / π) := by
  induction t with
  | @nil X z => simpa [P.mass_of_isZero z] using H.bandHigh_le a b X
  | @step A X B m t _ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    apply le_trans _ ((add_le_add ih (H.deficit_step a b t d l)).trans
      (le_of_eq (by ring)))
    apply le_trans _ (norm_add_le ..)
    exact le_of_eq (congrArg _ (by abel))

public lemma deficit (a b : ℝ) (t : C.Layers X m) :
    ‖(m.map (P.bandHigh W a b)).sum - P.bandHigh W a b X‖ ≤
      2 * K * √((m.map P.mass).sum * ((m.map P.mass).sum - P.mass X)) :=
  optimize H.nn (sub_nonneg.mpr (P.mass_layers t))
    (sub_le_self _ (P.mass_nonneg _)) (fun _ => H.deficit_bound a b t)

public lemma bandHigh_dist (a b : ℝ) (t : C.ext A X B) :
    ‖P.bandHigh W a b A - P.bandHigh W a b X‖ ≤ K * P.mass B * (3 + |b-a|) := by
  apply le_trans _ (add_le_add (H.deficit_step a b t (by norm_num) le_rfl)
    (H.bandHigh_le a b B)) |>.trans ?_
  · apply le_trans _ (norm_sub_le ..)
    exact le_of_eq (congrArg _ (by abel))
  · rw [mul_add _ 3, mul_assoc K _ 3]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ H.nn
    rw [← le_sub_iff_add_le', div_le_iff₀ Real.pi_pos]
    nlinarith [P.mass_triangle_left t, P.mass_nonneg B, Real.pi_gt_three]

end Capped
end OAI.NumberTheory.Langlands.Price
