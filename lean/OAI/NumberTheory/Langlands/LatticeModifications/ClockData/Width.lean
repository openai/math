module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Numerical properties of panel widths and volume

Signs, homogeneity/scaling, translation/folding, positivity, continuity.
See Paper 4 `tag:nominal`.
-/

public section

open Finset

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

variable {Leg : Type} (c : ClockData Leg)

section

variable {R : Type*} [Ring R]

@[simp] lemma signed_signed (w : c.Panel → R) : c.signed (c.signed w) = w := by
  funext i; cases i <;> simp

lemma span_scale {x y : c.Jump → R} (k : c.Panel → R) (h : ∀ j, y j = x j * k j.1) (i) :
    c.span y i = c.span x i * k i := by
  cases i <;> simp [h, add_mul, sub_mul, onset]

lemma map_span {S} [Ring S] (f : R →+* S) (x : c.Jump → R) (i) :
    f (c.span x i) = c.span (fun j => f (x j)) i := by
  cases i <;> simp

lemma map_signed {S} [Ring S] (f : R →+* S) (x : c.Panel → R) (i) :
    f (c.signed x i) = c.signed (fun j => f (x j)) i := by
  cases i <;> simp

end

lemma polar_eq_sum {C : Type*} [Fintype C] (cols : C → c.Color) (x : C → ℝ) :
    c.polar cols x = ∑ a, x a • c.len (cols a) := by
  funext j
  rw [polar_apply, Finset.sum_apply]; rfl

lemma Basic.span_pos {c : ClockData Leg} {t : c.Color} (h : c.Basic t) :
    ∀ i, 0 < c.span (c.len t) i
  | .inl _ => add_pos (c.len_pos ..) (c.len_pos ..)
  | .inr i => sub_pos.mpr (Real.exp_lt_exp.mpr
      (h.mono (.inr i) (show (0 : Fin 2) < 1 by decide)))

lemma span_polar_pos {C : Type*} [Fintype C] {cols : C → c.Color} {x : C → ℝ}
    (h : ∀ a, c.Basic (cols a)) (hx : 0 < x) (i) :
    0 < c.span (c.polar cols x) i := by
  rw [polar_eq_sum, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx.ne
  exact sum_pos' (fun b _ => mul_nonneg (hx.le b) ((h b).span_pos i).le)
    ⟨a, mem_univ _, mul_pos ((hx.le a).lt_of_ne ha) ((h a).span_pos i)⟩

variable [Fintype Leg]

section

variable {R : Type*} [Field R]

lemma map_volume {S} [Field S] (f : R →+* S) (w : c.Panel → R) :
    f (c.volume w) = c.volume (fun i => f (w i)) := by simp [volume]

lemma volume_scale {w v : c.Panel → R} (k : c.Panel → R) (h : ∀ i, v i = w i * k i) :
    c.volume v = c.volume w * ∏ i, k i ^ c.dim i := by
  simp only [volume, ← prod_mul_distrib, h, mul_pow, mul_div_right_comm]

lemma volume_smul (a : R) (w : c.Panel → R) :
    c.volume (a • w) = a ^ c.totalDim * c.volume w := by
  rw [volume_scale c (fun _ => a) (w := w) (v := a • w) (fun i => mul_comm ..), mul_comm,
    totalDim, prod_pow_eq_pow_sum]

lemma volume_signed (h : Even (∑ i, c.dim (.inl i))) (w : c.Panel → R) :
    c.volume (c.signed w) = c.volume w := by
  rw [c.volume_scale (Sum.elim (fun _ => -1) (fun _ => 1)) (w := w) (v := c.signed w) (by
    intro i; cases i <;> simp), Fintype.prod_sum_type]
  simp [prod_pow_eq_pow_sum, h.neg_one_pow]

variable [Algebra ℝ R]

lemma map_lenRR {S} [Field S] [Algebra ℝ S] (f : R →ₐ[ℝ] S)
    (r : Leg → ℝ) (x : c.Jump → R) :
    f (c.lenRR r x) = c.lenRR r (fun j => f (x j)) := by
  simp only [lenRR, map_div₀, AlgHom.commutes]
  congr 1
  rw [← AlgHom.coe_toRingHom, map_volume]
  simp_rw [map_span]

lemma lenRR_smul (a : R) (r : Leg → ℝ) (x : c.Jump → R) :
    c.lenRR r (a • x) = a ^ c.totalDim * c.lenRR r x := by
  simp only [lenRR, map_smul, volume_smul, mul_div_assoc]

lemma lenRR_add_shift (r s : Leg → ℝ) {x y : c.Jump → R}
    (h : ∀ j, y j = x j * algebraMap ℝ R (Real.exp (c.extend s j.1))) :
    c.lenRR (r + s) y = c.lenRR r x := by
  have ne : algebraMap ℝ R (c.vol s) ≠ 0 := by simpa using (c.vol_pos s).ne'
  rw [lenRR, lenRR, c.volume_scale _
    (span_scale c (fun i => algebraMap ℝ R (Real.exp (c.extend s i))) h)]
  simp_rw [← map_pow, ← map_prod]
  rw [← vol_prod_panel, vol_add, map_mul, mul_div_mul_right _ _ ne]

end

lemma lenRR_real (r : Leg → ℝ) (x : c.Jump → ℝ) :
    c.lenRR r x = c.volume (c.span x) / c.vol r := rfl

lemma volume_pos {w : c.Panel → ℝ} (h : ∀ i, 0 < w i) : 0 < c.volume w :=
  prod_pos fun i _ => div_pos (pow_pos (h i) _) (by positivity)

lemma lenRR_pos (r : Leg → ℝ) {x : c.Jump → ℝ} (h : ∀ i, 0 < c.span x i) : 0 < c.lenRR r x :=
  div_pos (c.volume_pos h) (c.vol_pos r)

variable (r s : Leg → ℝ) {C : Type*} [Fintype C] (cols : C → c.Color)

lemma nominal_smul (a) (x : C → ℝ) :
    c.nominal r cols (a • x) = a ^ c.totalDim * c.nominal r cols x := by
  simp only [nominal, map_smul, lenRR_smul]

lemma nominal_shift (x : C → ℝ) :
    c.nominal (r + s) (fun a => c.shift s (cols a)) x = c.nominal r cols x :=
  c.lenRR_add_shift r s (fun _ => c.polar_shift ..)

lemma nominal_fold (p) (f : Fold Leg) (x : C → ℝ) :
    c.nominal (r - f.lag p) (fun a => c.fold p f (cols a)) x = c.nominal r cols x :=
  c.nominal_shift r _ cols x

lemma nominal_pos {cols : C → c.Color} {x : C → ℝ}
    (h : ∀ a, c.Basic (cols a)) (hx : 0 < x) : 0 < c.nominal r cols x :=
  c.lenRR_pos r (c.span_polar_pos h hx)

lemma continuous_volume : Continuous (c.volume (R := ℝ)) := by
  unfold volume
  fun_prop

variable {X : Type*} [TopologicalSpace X] {r : X → Leg → ℝ} {g : X → C → c.Color}

lemma continuous_lenRR {u : X → c.Jump → ℝ} (hr : Continuous r) (hu : Continuous u) :
    Continuous (fun x => c.lenRR (r x) (u x)) := by
  have hs : Continuous (fun x => c.span (u x)) := by
    apply continuous_pi
    rintro (i | i) <;> simp only [span_inl, span_inr] <;> fun_prop
  exact (c.continuous_volume.comp hs).div (c.continuous_vol.comp hr)
    (fun _ => (c.vol_pos _).ne')

omit [Fintype Leg] in
lemma continuous_polar {u : X → C → ℝ} (hg : Continuous g) (hu : Continuous u) :
    Continuous (fun x => c.polar (g x) (u x)) := by
  apply continuous_pi; intro j
  simp only [polar_apply, len]
  fun_prop

lemma continuous_nominal {u : X → C → ℝ} (hr : Continuous r) (hg : Continuous g)
    (hu : Continuous u) : Continuous (fun x => c.nominal (r x) (g x) (u x)) :=
  c.continuous_lenRR hr (c.continuous_polar hg hu)

lemma continuous_fast {t : X → c.Color} (hr : Continuous r) (ht : Continuous t) :
    Continuous (fun x => c.fast (r x) (t x)) :=
  (c.continuous_vol.comp hr).mul (continuous_finsetProd _ fun i _ =>
    (((continuous_apply i).comp c.continuous_speed).comp ht).pow _)

section

variable (r s : Leg → ℝ) (t : c.Color)

lemma fast_pos : 0 < c.fast r t :=
  mul_pos (c.vol_pos r) (prod_pos fun i _ => pow_pos (c.speed_pos t i) _)

lemma fast_add : c.fast (r + s) t = c.fast r t * c.vol s := by
  simp only [fast, vol_add, mul_right_comm]

lemma fast_shift : c.fast (r + s) (c.shift s t) = c.fast r t := by
  simp only [fast, vol_add, speed_shift, div_pow, prod_div_distrib, ← c.vol_prod_panel]
  rw [mul_assoc, mul_div_cancel₀ _ (c.vol_pos s).ne']

lemma fast_fold (p) (f : Fold Leg) : c.fast (r - f.lag p) (c.fold p f t) = c.fast r t :=
  c.fast_shift r _ t

lemma kappa_speed :
    c.kappa r (c.speed t) = ((c.totalDim.factorial : ℝ) * c.fast r t)⁻¹ := by
  simp only [kappa, fast, inv_pow, prod_inv_distrib, div_eq_mul_inv, ← mul_inv]
  congr 1
  ring

end

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
