module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SubdivisionBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Calibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.PlanarFan

/-!
# More on standard charts

We check:
* size control with no length truncation and in arbitrary bounded
  aspect reference shapes;
* how charts pass from a subdivision to the original mesh.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal

variable {ι S : Type} [TopologicalSpace S] {M : Mesh ι} {p : ι → ℂ → S}
  {e : OpenPartialHomeomorph ℂ S} {K L : ℝ} {z w : ℂ}

lemma ReferenceAt.mono (h : ReferenceAt M p K e z) (hle : K ≤ L) :
    ReferenceAt M p L e z :=
  let ⟨i,b,hb,g,pos,bnd,eq⟩ := h
  ⟨i,b,hb,g,pos,bnd.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)),eq⟩

lemma Reference.mono (h : Reference M p K e) (hle : K ≤ L) :
    Reference M p L e where
  bounded := h.bounded
  lines := h.lines.mono fun _ ⟨hz,no⟩ => ⟨hz,fun g => no (g.mono hle)⟩
  upper z hz w hw := (h.upper z hz w hw).trans (mul_le_mul_of_nonneg_right hle dist_nonneg)
  lower z hz w hw :=
    (h.lower z hz w hw).trans
      (mul_le_mul_of_nonneg_right hle (tread_nonneg p zero_le_one ..))

lemma Standard.mono (h : Standard M p K e) (hK : 0 < K) (hle : K ≤ L) :
    Standard M p L e where
  toReference := h.toReference.mono hle
  source := h.source
  target := fun _ hx => h.target (lt_of_lt_of_le hx (inv_anti₀ hK hle))

lemma Standard.upper_cap (h : Standard M p K e) (hK : 0 ≤ K) (r : ℝ)
    (hz : z ∈ e.source) (hw : w ∈ e.source) :
    tread p r (e z) (e w) ≤ K * dist z w := by
  rcases le_total r 1 with hr|hr
  · exact (tread_mono p hr ..).trans (h.upper z hz w hw)
  let f := tread p r (e z)
  have hr₀ : 0 ≤ r := by linarith
  have hf : FaceLip 1 (fun i => f ∘ p i) := by
    simpa [f] using faceLip_tread p hr₀ (e z) 1
  have g : LipschitzOnWith ⟨K,hK⟩ (f ∘ e) e.source := by
    refine lipschitzOnWith_of_pointwise (by rw [h.source]; exact convex_ball ..) fun x hx => ?_
    have ev : ∀ᶠ y in 𝓝 x, K * dist x y < 1 :=
      (show Continuous (fun y => K * dist x y) by fun_prop).continuousAt.eventually
        (eventually_lt_nhds (by simp))
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    have u := h.upper x hx y hy'
    have := hf.dist_le_tread (u.trans_lt hy)
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans u
  simpa [f,tread_self p hr₀, Real.dist_eq, abs_of_nonneg (tread_nonneg p hr₀ ..)] using!
    g.dist_le_mul z hz w hw

/-- Full chain-length control in any bounded-aspect reference shapes,
normalized to unit mesh size. -/
lemma Standard.placement (h : Standard M p K e) (hK : 0 < K)
    {a} {A : ℝ≥0} (ha : Aspect (ι := ι) a A) :
    (∀ z ∈ e.source, ∀ w ∈ e.source,
      (∀ d, Pace p a (e z) (e w) d → dist z w ≤ K * A * d) ∧
      ∀ r > K * A * dist z w, ∃ d < r, Pace p a (e z) (e w) d) ∧
    (∀ x d, Pace p a x (e 0) d → d < (K * A)⁻¹ → x ∈ e.target) := by
  have hA : 0 < (A:ℝ) := by exact_mod_cast one_pos.trans_le ha.one_le
  constructor
  · intro z hz w hw
    constructor
    · intro d hd
      obtain ⟨_,hs,t⟩ := hd.trail ha
      rw [mul_assoc]
      exact (h.lower z hz w hw).trans
        (mul_le_mul_of_nonneg_left ((t.tread_le 1).trans hs) hK.le)
    · intro r hr
      have lt : K * dist z w < r / A := by
        rw [lt_div_iff₀ hA, mul_right_comm]
        exact hr
      obtain ⟨d,t,hd⟩ := exists_trail ((h.upper_cap hK.le (r/A) hz hw).trans_lt lt) le_rfl
      obtain ⟨s,hs,pace⟩ := t.pace ha
      exact ⟨s,hs.trans_lt ((lt_div_iff₀' hA).mp hd),pace⟩
  · intro x d hd hlt
    obtain ⟨_,hs,t⟩ := hd.trail ha
    refine h.target (((t.tread_le 1).trans hs).trans_lt ?_)
    rw [← lt_div_iff₀' hA, div_eq_mul_inv, ← mul_inv]
    exact hlt

/-! ## Charts in subdivisions also work at original scale -/

lemma det_scaled (g : ℂ →L[ℝ] ℂ) (r : ℝ) : (r • g).det = r^2 * g.det := by
  have h := LinearMap.det_smul r g.toLinearMap
  rw [Complex.finrank_real_complex] at h
  exact h

lemma reference_scaled {g : ℂ →L[ℝ] ℂ} {s : ℝ}
    (hp : 0 < s * g.det) (hb : ‖g‖ ^ 2 ≤ K * |g.det|)
    {r : ℝ} (hr : r ≠ 0) :
    0 < s * (r • g).det ∧ ‖r • g‖ ^ 2 ≤ K * |(r • g).det| := by
  rw [det_scaled, mul_left_comm, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, abs_mul, abs_of_nonneg (sq_nonneg r), mul_left_comm K]
  exact ⟨mul_pos (sq_pos_of_ne_zero hr) hp, mul_le_mul_of_nonneg_left hb (sq_nonneg _)⟩

lemma ReferenceAt.coarser {n : ℕ}
    (h : ReferenceAt (M.refine n) (loom p n) K e z) :
    ReferenceAt M p K e z := by
  obtain ⟨⟨i,u⟩,b,hb,g,hp,bd,eq⟩ := h
  have : (M.refine n).sign (i,u) = M.sign i := by simp [Mesh.sign,M.refine_neg]
  rw [this] at hp
  obtain ⟨hp',bd'⟩ := reference_scaled hp bd u.scale_ne
  refine ⟨i,_,u.mapsTo_interior hb,_,hp',bd',?_⟩
  filter_upwards [eq] with w hw
  rw [hw]
  simp [loom,u.map_eq,smul_add,add_assoc]

lemma Standard.coarser {n : ℕ}
    (h : Standard (M.refine n) (loom p n) K e) (hK : 0 < K) :
    Standard M p (K / step n) e := by
  have hs := step_pos n
  have hle : K ≤ K / step n := by
    rw [le_div_iff₀ hs]
    exact mul_le_of_le_one_right hK.le (step_le_one n)
  have low (x y) :
      tread (loom p n) 1 x y ≤ tread p 1 x y / step n := by
    rw [le_div_iff₀' hs, tread_loom p n zero_le_one, mul_one]
    exact tread_mono p (step_le_one n) ..
  refine
    { bounded := h.bounded
      lines := h.lines.mono fun _ ⟨hz,no⟩ => ⟨hz,fun g => no (g.coarser.mono hle)⟩
      upper := fun z hz w hw => ?_
      lower := fun z hz w hw => (h.lower z hz w hw).trans ?_
      source := h.source
      target := fun x hx => ?_ }
  · have le := mul_le_mul_of_nonneg_left (h.upper_cap hK.le (step n)⁻¹ hz hw) hs.le
    rw [tread_loom p n (inv_pos.mpr hs).le,mul_inv_cancel₀ hs.ne'] at le
    exact le.trans ((mul_le_of_le_one_left (mul_nonneg hK.le dist_nonneg) (step_le_one n)).trans
      (mul_le_mul_of_nonneg_right hle dist_nonneg))
  · rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (low _ _) hK.le
  · refine h.target ((low _ _).trans_lt ?_)
    rw [div_lt_iff₀' hs, ← div_eq_mul_inv, ← inv_div]
    exact hx

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
