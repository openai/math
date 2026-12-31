module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Saturation

/-! Stable probes above a PSD threshold. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace Laws

variable [Fintype ι] (L : Laws A a V) {q : Sq n Unit}
include L

private lemma bump_attach (hd : Herm A D) (hx : Column A x) (hq : Herm A q) (s : ℝ) :
    V.v (bump a (attach D (col x) q) (.inr ()) s) =
      V.v (augment a D x (width a q () + s)) := by
  classical
  refine L.congr ((hd.attach hx.col hq).bump ..) (hd.augment hx ..) ⟨?_,?_⟩
  · rintro (i|⟨⟩)
    · simp [bump,attach,augment,single]
    · simp [bump,attach,augment]
      apply mul_left_cancel₀ L.pos.ne'
      rw [mul_add, width_diag L.n_pos L.pos.ne', width_diag L.n_pos L.pos.ne']
      rfl
  · rintro (i|⟨⟩) (j|⟨⟩) h
    · simp [bump,attach,augment,single]
    · simp [bump,attach,augment,single,col]
    · simp [bump,attach,augment,single,col]
    · exact (h rfl).elim

lemma augment_eq (hd : Herm A D) (hx : Column A x) (hq : Herm A q) :
    V.v (augment a D x (width a q ())) = V.v (attach D (col x) q) := by
  simpa [bump,diagVal] using (L.bump_attach hd hx hq 0).symm

lemma positive_probe (hd : Herm A D) (hx : Column A x) (hq : Herm A q)
    (hp : PSD (attach D (col x) q)) :
    V.v (attach D (col x) q) = width a q () * V.v D - V.R a D x := by
  classical
  have he := hd.attach hx.col hq
  have hl : V.loss a D x (width a q ()) = V.R a D x := by
    refine L.loss_eq_R_of_saturated hd hx (fun s hs => ?_)
    rw [Volume.delta,bump_probe, L.augment_eq hd hx hq, ← L.bump_attach hd hx hq]
    have hdel : V.v D = V.v (delete (attach D (col x) q) (.inr ())) :=
      L.perm probeEquiv (he.delete _)
    rw [hdel]
    exact L.saturation he hp _ hs
  rw [← hl, Volume.loss, L.augment_eq hd hx hq, sub_sub_cancel]

lemma augment_mono (hd : Herm A D) (hx : Column A x) {t s : ℝ} (h : t ≤ s) :
    V.v (augment a D x t) ≤ V.v (augment a D x s) := by
  refine L.mono (hd.augment hx ..) (hd.augment hx ..) ?_
  let z : ι ⊕ Unit → Mat n := Sum.elim 0 fun _ => 1
  have he : augment a D x s - augment a D x t = ((s-t)/a) • sqr z := by
    ext (i|i) (j|j) : 1 <;> simp [augment,attach,sqr,z,diagVal,sub_div,sub_smul]
  rw [he]
  exact (psd_sqr _).smul (div_nonneg (sub_nonneg.mpr h) L.pos.le)

lemma exact_probe (hd : Herm A D) (hx : Column A x) (hq : Herm A q)
    (hp : PSD (attach D (col x) q)) (he : V.R a D x = width a q () * V.v D)
    (t : ℝ) :
    V.v (augment a D x t) = max (t - width a q ()) 0 * V.v D := by
  have hz : V.v (augment a D x (width a q ())) = 0 := by
    rw [L.augment_eq hd hx hq, L.positive_probe hd hx hq hp, he, sub_self]
  rcases le_total t (width a q ()) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    exact ((L.augment_mono hd hx h).trans_eq hz).antisymm (L.range (hd.augment hx ..)).1
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hlo := L.loss_mono hd hx h
    have hup := L.loss_le_R hd hx t
    unfold Volume.loss at hlo hup
    linarith

lemma R_smul (hd : Herm A D) (hx : Column A x) {t : ℝ} (ht : 0 < t) :
    V.R a D (t • x) = t^2 * V.R a D x := by
  have h : Tendsto (fun s : ℝ => s * t^2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using! ((continuous_id.mul continuous_const).continuousWithinAt (x := (0:ℝ))).tendsto_nhdsWithin
      (show MapsTo (fun s : ℝ => s * t^2) (Ioi 0) (Ioi 0) from
        fun _ hs => mul_pos (show (0:ℝ) < _ from hs) (sq_pos_of_pos ht))
  refine tendsto_nhds_unique_of_eventuallyEq (L.tendsto_backward hd (hx.smul t))
    (((L.tendsto_backward hd hx).comp h).const_mul _) ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rw [sqr_smul,smul_smul,Function.comp_apply]
  field_simp

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
