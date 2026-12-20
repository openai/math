module

public import OAI.NumberTheory.ShaAV.Analytic.Composition

/-!
# Gauss estimates for inverses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology
variable [Finite ι]

lemma Analytic.inv_one_sub (hf : w.Analytic r f)
    (h : ∀ x ∈ w.disc r, w.v (f x) < 1) :
    w.Analytic r (fun x => (1 - f x)⁻¹) := by
  refine analytic_of_approx fun s _ hsr ε he => ?_
  obtain ⟨a, ha, ha'⟩ := hf.strict_bound_of_lt h hsr
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos he (sub_pos.mpr ha)) ha
  refine ⟨_, w.analytic_sum (Finset.range n)
    (fun k _ => (hf.restrict (fun i => (hsr i).le)).pow k), fun x hx => ?_⟩
  have hb := ha' x (w.disc_subset_cdisc hx)
  have hlo : 1 - a ≤ w.v (1 - f x) := by
    apply sub_le_iff_le_add.mpr
    simpa using (w.v.add_le (1 - f x) (f x)).trans (add_le_add le_rfl hb)
  have hne : 1 - f x ≠ 0 := by
    intro h0
    simpa [h0] using (sub_pos.mpr ha).trans_le hlo
  apply le_of_mul_le_mul_right _ ((sub_pos.mpr ha).trans_le hlo)
  rw [← map_mul, sub_mul, geom_sum_mul_neg, inv_mul_cancel₀ hne,
    sub_right_comm, sub_self, zero_sub, w.v.map_neg, map_pow]
  exact (pow_le_pow_left₀ (w.v.nonneg _) hb n).trans
    (hn.le.trans (mul_le_mul_of_nonneg_left hlo he.le))

lemma ne_zero_of_v_sub_lt {a c : ℂ} (h : w.v (a - c) < w.v c) : a ≠ 0 := by
  rintro rfl
  simp at h

lemma Analytic.inv_near (hf : w.Analytic r f) {c : ℂ}
    (h : ∀ x ∈ w.disc r, w.v (f x - c) < w.v c) :
    w.Analytic r (fun x => (f x)⁻¹) := by
  refine Analytic.of_pos fun hr => ?_
  have hc : 0 < w.v c := (w.v.nonneg _).trans_lt (h _ (w.zero_mem_disc hr))
  have hc' : c ≠ 0 := by rintro rfl; simp at hc
  let g x := (c - f x) * c⁻¹
  have hg : w.Analytic r g :=
    ((w.analytic_const r c).sub hf).mul (w.analytic_const r c⁻¹)
  have hg' (x) (hx : x ∈ w.disc r) : w.v (g x) < 1 := by
    rw [show g x = (c - f x) / c from (div_eq_mul_inv ..).symm, map_div₀, div_lt_one hc,
      w.v.map_sub]
    exact h x hx
  refine ((hg.inv_one_sub hg').mul (w.analytic_const r c⁻¹)).congr fun x _ => ?_
  change (1 - (c - f x) * c⁻¹)⁻¹ * c⁻¹ = (f x)⁻¹
  rw [← mul_inv, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hc', mul_one,
    sub_sub_cancel]

lemma Analytic.inv (hf : w.Analytic r f)
    (h : ∀ x ∈ w.disc r, w.v (f x - f 0) < w.v (f 0)) :
    w.Analytic r (fun x => (f x)⁻¹) :=
  hf.inv_near h

lemma HasSeries.inv_of_analytic (hf : w.HasSeries r f F)
    (hg : w.Analytic r (fun x => (f x)⁻¹))
    (hn : ∀ x ∈ w.disc r, f x ≠ 0) :
    w.HasSeries r (fun x => (f x)⁻¹) F⁻¹ := by
  refine HasSeries.of_pos fun hr => ?_
  let G := w.series (fun x => (f x)⁻¹)
  have h : w.HasSeries r (fun _ => 1) (F * G) :=
    (hf.mul hg.hasSeries).congr fun x hx => mul_inv_cancel₀ (hn x hx)
  have hc : MvPowerSeries.constantCoeff F ≠ 0 := by
    rw [hf.constantCoeff hr]
    exact hn _ (w.zero_mem_disc hr)
  have he : F⁻¹ = G := by
    calc
      _ = (F * G) * F⁻¹ := by rw [h.unique (w.hasSeries_one r) hr, one_mul]
      _ = G := by rw [mul_right_comm, MvPowerSeries.mul_inv_cancel F hc, one_mul]
  rw [he]
  exact hg.hasSeries

lemma HasSeries.inv_near (hf : w.HasSeries r f F) {c : ℂ}
    (h : ∀ x ∈ w.disc r, w.v (f x - c) < w.v c) :
    w.HasSeries r (fun x => (f x)⁻¹) F⁻¹ :=
  hf.inv_of_analytic (hf.analytic.inv_near h)
    fun x hx => ne_zero_of_v_sub_lt (h x hx)

lemma HasSeries.inv (hf : w.HasSeries r f F)
    (h : ∀ x ∈ w.disc r, w.v (f x - f 0) < w.v (f 0)) :
    w.HasSeries r (fun x => (f x)⁻¹) F⁻¹ :=
  hf.inv_near h

lemma Converges.inv (hf : w.Converges r F)
    (hn : ∀ x ∈ w.disc r, w.v (w.sum F x - constantCoeff F) < w.v (constantCoeff F)) :
    w.Converges r F⁻¹ :=
  (hf.hasSeries.inv_near hn).converges

lemma Converges.sum_inv (hf : w.Converges r F)
    (hn : ∀ x ∈ w.disc r, w.v (w.sum F x - constantCoeff F) < w.v (constantCoeff F))
    (hx : x ∈ w.disc r) :
    w.sum F⁻¹ x = (w.sum F x)⁻¹ :=
  (hf.hasSeries.inv_near hn).sum_eq hx

lemma Converges.sum_inv_of_converges (hf : w.Converges r F)
    (hi : w.Converges r F⁻¹) (hc : constantCoeff F ≠ 0) (hx : x ∈ w.disc r) :
    w.sum F⁻¹ x = (w.sum F x)⁻¹ := by
  have h : w.sum F x * w.sum F⁻¹ x = 1 := by
    rw [← hf.sum_mul hi hx, MvPowerSeries.mul_inv_cancel F hc, sum_one]
  exact (inv_eq_of_mul_eq_one_right h).symm

variable {c : ℂ}

omit [Finite ι] in
lemma converges_of_sub_C (h : w.Converges r (F - C c)) : w.Converges r F := by
  simpa using h.add (w.converges_C r c)

omit [Finite ι] in
lemma sum_sub_C (h : w.Converges r (F - C c)) (hx : x ∈ w.disc r) :
    w.sum (F - C c) x = w.sum F x - c := by
  rw [(converges_of_sub_C h).sum_sub (w.converges_C _ _) hx, sum_C]

omit [Finite ι] in
lemma Gauss.near_C (h : w.Gauss r (F - C c) B) (x) (hx : x ∈ w.disc r) :
    w.v (w.sum F x - c) ≤ B := by
  rw [← sum_sub_C h.converges hx]
  exact h.bound x hx

omit [Finite ι] in
lemma Gauss.isUnit_near (h : w.Gauss r (F - C c) B) (hB : B < w.v c)
    (hr : ∀ i, 0 < r i) : IsUnit F := by
  have hne := ne_zero_of_v_sub_lt ((h.near_C _ (w.zero_mem_disc hr)).trans_lt hB)
  simpa [isUnit_iff_constantCoeff] using hne

lemma Gauss.hasSeries_inv_near (h : w.Gauss r (F - C c) B) (hB : B < w.v c) :
    w.HasSeries r (fun x => (w.sum F x)⁻¹) F⁻¹ :=
  (converges_of_sub_C h.converges).hasSeries.inv_near
    (fun x hx => (h.near_C x hx).trans_lt hB)

/-- Inverse estimate for a series close to a nonzero constant. -/
lemma Gauss.inv_near (h : w.Gauss r (F - C c) B) (hB : B < w.v c) :
    w.Gauss r F⁻¹ (w.v c - B)⁻¹ := by
  refine (h.hasSeries_inv_near hB).gauss fun x hx => ?_
  rw [map_inv₀]
  apply inv_anti₀ (sub_pos.mpr hB)
  apply sub_le_iff_le_add.mpr
  have hv : w.v (c - w.sum F x) ≤ B := by rw [w.v.map_sub]; exact h.near_C x hx
  simpa using (w.v.add_le (w.sum F x) (c - w.sum F x)).trans (add_le_add le_rfl hv)

lemma Gauss.inv_one (h : w.Gauss r (F - 1) B) (hB : B < 1) :
    w.Gauss r F⁻¹ (1 - B)⁻¹ := by
  have h' : w.Gauss r (F - C 1) B := by simpa
  simpa using h'.inv_near (by simpa)

omit [Finite ι] in
lemma Gauss.isUnit_one (h : w.Gauss r (F - 1) B) (hB : B < 1)
    (hr : ∀ i, 0 < r i) : IsUnit F := by
  have h' : w.Gauss r (F - C 1) B := by simpa
  exact h'.isUnit_near (by simpa) hr

lemma Gauss.sum_inv_one (h : w.Gauss r (F - 1) B) (hB : B < 1) (hx : x ∈ w.disc r) :
    w.sum F⁻¹ x = (w.sum F x)⁻¹ := by
  have h' : w.Gauss r (F - C 1) B := by simpa
  exact (h'.hasSeries_inv_near (by simpa)).sum_eq hx

lemma Gauss.near_constant_lt
    (h : w.Gauss r (F - C (constantCoeff F)) B) (hB : 0 < B)
    (x) (hx : x ∈ w.disc r) :
    w.v (w.sum F x - constantCoeff F) < B := by
  rw [← sum_sub_C h.converges hx]
  exact h.lt (by simp) hB hx

omit [Finite ι] in
private lemma lower_near {x : ℂ} (hx : w.v (x - c) < B)
    (hB : w.loss 2 * B ≤ w.v c) : B ≤ w.v x := by
  have hpos : 0 < w.loss 2 := by cases w <;> norm_num
  have h := w.v_sub x (x - c)
  rw [sub_sub_cancel] at h
  exact (le_max_iff.mp (le_of_mul_le_mul_left (hB.trans h) hpos)).resolve_right hx.not_ge

lemma Gauss.hasSeries_inv_loss
    (h : w.Gauss r (F - C (constantCoeff F)) B) (hB : 0 < B)
    (hc : w.loss 2 * B ≤ w.v (constantCoeff F)) :
    w.HasSeries r (fun x => (w.sum F x)⁻¹) F⁻¹ := by
  have hone : 1 ≤ w.loss 2 := by cases w <;> norm_num
  exact (converges_of_sub_C h.converges).hasSeries.inv_near
    (fun x hx => (h.near_constant_lt hB x hx).trans_le
      ((le_mul_of_one_le_left hB.le hone).trans hc))

/-- Inverse estimate, with an archimedean-only loss. -/
lemma Gauss.inv_loss
    (h : w.Gauss r (F - C (constantCoeff F)) B) (hB : 0 < B)
    (hc : w.loss 2 * B ≤ w.v (constantCoeff F)) :
    w.Gauss r F⁻¹ B⁻¹ := by
  refine (h.hasSeries_inv_loss hB hc).gauss fun x hx => ?_
  rw [map_inv₀]
  exact inv_anti₀ hB (lower_near (h.near_constant_lt hB x hx) hc)

lemma Gauss.inv_ultra [Mist.Ultra w.v]
    (h : w.Gauss r F B) (hc : w.v (constantCoeff F) = B) (hB : 0 < B) :
    w.Gauss r F⁻¹ B⁻¹ := by
  have h' : w.Gauss r (F - C (constantCoeff F)) B := by
    simpa [w.loss_ultra, hc] using h.sub (w.gauss_C r (constantCoeff F))
  exact h'.inv_loss hB (by simp [w.loss_ultra, hc])

lemma Gauss.sum_inv_ultra [Mist.Ultra w.v]
    (h : w.Gauss r F B) (hc : w.v (constantCoeff F) = B) (hB : 0 < B)
    (hx : x ∈ w.disc r) :
    w.sum F⁻¹ x = (w.sum F x)⁻¹ :=
  h.converges.sum_inv_of_converges (h.inv_ultra hc hB).converges
    (by intro he; rw [he, map_zero] at hc; exact hB.ne hc) hx

end OAI.NumberTheory.RankCircuits.EC.World
