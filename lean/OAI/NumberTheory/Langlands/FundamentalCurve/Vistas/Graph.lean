module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Packet
import Mathlib.MeasureTheory.Measure.Support

/-!
# Gram identities on corner events
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Gram Spec _root_.MeasureTheory
open scoped Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] {q : TimeMode G} {d : ℕ} [NeZero d]
  {D : Data q.Mat} {f : Frames d D}
  (hD : Laws q.ρ d D) (hf : ValidFrames q.ρ f)

theorem cond_ae {X : Type} [MeasurableSpace X] {P : X → Prop}
    {μ : Measure X} {e : Set X} (he : MeasurableSet e)
    (h : ∀ᵐ x ∂μ, x ∈ e → P x) :
    ∀ᵐ x ∂cond μ e, P x := by
  rw [← ae_restrict_iff' he] at h
  rw [ae_iff] at *
  rw [cond, Measure.smul_apply, h, smul_zero]

variable {e : Set (D.W (Fin d))}
include hD hf

theorem meas_pairEvent (he : MeasurableSet e) : MeasurableSet (pairEvent f e) :=
  ((hD.mp _).measurable he).inter ((hD.mp _).measurable hf.good)

theorem meas_quadEvent (he : MeasurableSet e) : MeasurableSet (quadEvent f e) :=
  ((hD.mp _).measurable (meas_pairEvent hD hf he)).inter
    ((hD.mp _).measurable (meas_pairEvent hD hf hf.good))

omit hD hf in
theorem combo_ref (f : Frames d D) (w : D.W (Two d)) (x) :
    Gram.combo (f.Y w) 1 x = Spec.combo x (yref f w) := by
  simp [Gram.combo, Spec.combo, yref, Int.cast_smul_eq_zsmul]


theorem selfFee (he : MeasurableSet e) (hsub : e ⊆ f.good) (x : Fin d → ℤ) :
    ∀ᵐ w ∂pairLaw f e,
      fee2 D x w = ‖Spec.combo x (yref f w)‖ ^ 2 ∧
      D.fee (fun _ => 1) x (D.pull .inl w) = ‖Spec.combo x (yref f w)‖ ^ 2 := by
  apply cond_ae (meas_pairEvent hD hf he)
  filter_upwards [hf.self 1 1 x] with w hw
  intro he'
  simpa [combo_ref, fee2] using hw ⟨hsub he'.1, he'.2⟩

theorem crossFee (he : MeasurableSet e) (hsub : e ⊆ f.good)
    (t : TimeGroup G) (x x' : Fin d → ℤ) :
    ∀ᵐ w ∂quadLaw f e,
      fee4 D (q.S t) x x' w =
        ‖Gram.combo (f.Y (D.pull .inl w)) (q.S t) x +
          f.R (D.pull (e24 d) w) (Spec.combo x' (yref f (D.pull .inr w)))‖ ^ 2 := by
  apply cond_ae (meas_quadEvent hD hf he)
  filter_upwards [hf.cross (Real.sqrt t.scale) 1 t 1 x x'] with w hw
  intro he'
  simpa [combo_ref, fee4, TimeMode.S_apply, e24] using hw ⟨hsub he'.1.1, he'.1.2⟩ he'.2

omit hD hf [NeZero d] in
theorem combo_mark (y : BasisLabel d q.Mat) (j t x) :
    Gram.combo y t (mark j x) = x () • y j t := by
  simp [Gram.combo, mark, Pi.single_apply, Int.cast_smul_eq_zsmul]


def cost (x x' : Fin d → ℤ) (y : Window (BasisVal d) d) : ℝ :=
  ‖Spec.combo x y.1.1 + y.2 (Spec.combo x' y.1.2)‖ ^ 2

theorem refFee (x x' : Fin d → ℤ) :
    ∀ᵐ w ∂quadLaw f f.good, fee4 D 1 x x' w = cost x x' (window f (yref f) w) := by
  simpa only [map_one, combo_ref, cost, window] using
    crossFee hD hf hf.good Set.Subset.rfl 1 x x'

theorem slotFee (he : MeasurableSet e) (hsub : e ⊆ f.good)
    (j : Fin d) (t : TimeGroup G) (x : Unit ⊕ Fin d → ℤ) :
    ∀ᵐ w ∂quadLaw f e,
      fee4 D (q.S t) (mark j (x ∘ Sum.inl)) (x ∘ Sum.inr) w =
        FrameBridge.square j t x (window f f.Y w) := by
  simpa only [combo_mark, FrameBridge.square, window, Function.comp_apply] using
    crossFee hD hf he hsub t (mark j (x ∘ Sum.inl)) (x ∘ Sum.inr)

omit hD hf [NeZero d]

@[local fun_prop] theorem continuous_combo (x : Fin d → ℤ) :
    Continuous (Spec.combo (V := V d) x) := by
  unfold Spec.combo
  fun_prop

theorem continuous_cost (x x' : Fin d → ℤ) : Continuous (cost x x') := by
  unfold cost
  fun_prop

theorem continuous_square (j : Fin d) (t : TimeGroup G) (x : Unit ⊕ Fin d → ℤ) :
    Continuous (FrameBridge.square (V := V d) (q := q) j t x) := by
  unfold FrameBridge.square
  fun_prop


theorem continuous_score (q : ℚ) (x : Fin d → ℤ) :
    Continuous (Spec.score (V := V d) q x) := by
  unfold Spec.score
  fun_prop

end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

end
end

/-!
# Focusing the Gram frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Gram FrameBridge _root_.MeasureTheory
open scoped Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] {q : TimeMode G} {d : ℕ} [NeZero d]
  {D : Data q.Mat} {f : Frames d D}

def normCol (y : BasisLabel d q.Mat) : Fin d → ℝ := fun j => ‖y j 1‖ ^ 2

def band (f : Frames d D) (c : Fin d → ℝ) (ε : ℝ) : Set (BasisLabel d q.Mat) :=
  f.K ∩ normCol ⁻¹' Metric.ball c ε

def model (f : Frames d D) (c : Fin d → ℝ) : Model q (Fin d) (V d) := ⟨f.K, c⟩

def normFee (D : Data q.Mat) (w : D.W (Fin d)) : Fin d → ℝ :=
  fun j => D.fee (fun _ => 1) (mark j 1) w

def event (f : Frames d D) (c : Fin d → ℝ) (ε : ℝ) : Set (D.W (Fin d)) :=
  f.good ∩ normFee D ⁻¹' Metric.ball c ε

variable (hD : Laws q.ρ d D) (hf : ValidFrames q.ρ f)
    {c : Fin d → ℝ} {ε : ℝ}

include hf

theorem model_good : (model f c).Good where
  compact := hf.compact
  independent y hy := by simpa using hf.basis y hy 1

theorem band_meas : MeasurableSet (band f c ε) := by
  have hc : Continuous (normCol (d := d) (q := q)) := by unfold normCol; fun_prop
  exact hf.compact.measurableSet.inter (hc.measurable measurableSet_ball)

theorem norm_scale {y : BasisLabel d q.Mat} (hy : y ∈ f.K) (j z) :
    ‖y j (q.S z)‖ ^ 2 = z.scale * normCol y j := by
  have h : ‖y j (q.ρ z)‖ = ‖y j 1‖ := by
    simpa [combo_mark] using hf.norm y hy z (mark j 1)
  rw [TimeMode.S_apply, map_smul, norm_smul, h, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt z.scale_pos.le]
  rfl

theorem band_near {y : BasisLabel d q.Mat} (hy : y ∈ band f c ε) :
    (model f c).Near ε y := by
  refine ⟨hy.1, fun j z => ?_⟩
  have hj : dist (normCol y j) (c j) < ε :=
    (dist_le_pi_dist _ _ _).trans_lt (Metric.mem_ball.mp hy.2)
  rw [norm_scale hf hy.1, ← mul_sub, abs_mul, abs_of_pos z.scale_pos, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hj.le z.scale_pos.le

include hD

omit hf in
theorem normFee_meas : Measurable (normFee D (d := d)) := by
  refine Measurable.of_eval fun j => (hD.fees _).meas _ (fun _ => ⟨1, 1, ?_⟩) _
  simp

theorem event_meas : MeasurableSet (event f c ε) :=
  hf.good.inter (normFee_meas hD measurableSet_ball)

theorem event_band :
    ∀ᵐ y ∂(pairLaw f (event f c ε)).map f.Y, y ∈ band f c ε := by
  apply (ae_map_iff hf.meas_Y.aemeasurable (band_meas hf)).mpr
  apply cond_ae (meas_pairEvent hD hf (event_meas hD hf))

  filter_upwards [ae_all_iff.mpr (fun j => hf.self 1 1 (mark j 1))] with w hw
  intro he
  refine ⟨hf.mem _, ?_⟩
  have ht : normFee D (D.pull .inl w) = normCol (f.Y w) := by
    ext j
    simpa [combo_mark, normCol, normFee] using (hw j ⟨he.1.1, he.2⟩).2
  rw [Set.mem_preimage, ← ht]
  exact he.1.2

theorem exists_event_pos :
    ∃ c, ∀ ε, 0 < ε → 0 < D.law _ (event f c ε) := by
  let μ := ((D.law (Fin d)).restrict f.good).map (normFee D)
  have hp : 0 < μ Set.univ := by
    rw [Measure.map_apply (normFee_meas hD) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact hf.pos
  obtain ⟨c, hc⟩ := Measure.nonempty_support (Measure.measure_univ_pos.mp hp)
  refine ⟨c, fun ε hε => ?_⟩
  rw [Measure.mem_support_iff_forall] at hc
  have hm := hc _ (Metric.ball_mem_nhds _ hε)
  rw [Measure.map_apply (normFee_meas hD) measurableSet_ball,
    Measure.restrict_apply (normFee_meas hD measurableSet_ball), Set.inter_comm] at hm
  exact hm

end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas
