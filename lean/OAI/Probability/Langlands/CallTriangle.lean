module

public import OAI.Probability.Langlands.Lorenz
public import OAI.Probability.Langlands.QuantileRep
public import OAI.Probability.Langlands.ConvexOrder.ConvexComparison

/-!
# Triangle inequalities via calls

For equal mass measures with means adding correctly, triangle inequality on calls is
equivalent to domination of the target law in convex order by the comonotone sum.
We argue via Lorenz duality, avoiding having to express an infimal convolution via an
explicitly achieving split.

Yields Minkowski and tail Minkowski as in P7 Wave interpolation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace OAI.Probability.Langlands

/-- Sum under the comonotone coupling (same mass). -/
def qsum (μ ν : Measure ℝ) : Measure ℝ :=
  (rankMeasure (μ.real univ)).map (fun r ↦ qdown μ r + qdown ν r)

instance (μ ν : Measure ℝ) : IsFiniteMeasure (qsum μ ν) := by
  unfold qsum; infer_instance

variable {μ ν ρ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

lemma real_qsum (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (qsum μ ν).real univ = μ.real univ := by
  rw [qsum, real_map_univ (by fun_prop), real_rankMeasure_univ measureReal_nonneg]

lemma integrable_qsum (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable id (qsum μ ν) :=
  (integrable_id_map (by fun_prop)).mpr
    (((integrable_qdown μ).mpr hμ).add ((integrable_qdown ν).mpr hν)).restrict

lemma qdown_qsum (hm : μ.real univ = ν.real univ) (r : ℝ) :
    qdown (qsum μ ν) r = qdown μ r + qdown ν r := by
  by_cases hr : r ∈ Ioo 0 (μ.real univ)
  · apply qdown_of_left (by fun_prop) _ hr
      ((qdown_left μ hr).add (qdown_left ν (hm ▸ hr)))
    exact fun _ hx _ hy h ↦ add_le_add (qdown_antitoneOn μ hx hy h)
      (qdown_antitoneOn ν (hm ▸ hx) (hm ▸ hy) h)
  · rw [qdown_of_notMem (μ := qsum μ ν) (by rwa [real_qsum]),
      qdown_of_notMem hr, qdown_of_notMem (μ := ν) (hm ▸ hr), add_zero]

lemma lorenz_qsum (hμ : Integrable id μ) (hν : Integrable id ν)
    (hm : μ.real univ = ν.real univ) (r : ℝ) :
    lorenz (qsum μ ν) r = lorenz μ r + lorenz ν r := by
  simp only [lorenz, qdown_qsum hm]
  exact integral_add ((integrable_qdown μ).mpr hμ).restrict ((integrable_qdown ν).mpr hν).restrict

lemma integral_qsum (hμ : Integrable id μ) (hν : Integrable id ν)
    (hm : μ.real univ = ν.real univ) :
    (∫ x, x ∂(qsum μ ν)) = (∫ x, x ∂μ) + ∫ x, x ∂ν := by
  rw [← lorenz_mass, real_qsum, lorenz_qsum hμ hν hm, lorenz_mass, hm, lorenz_mass]

lemma convexOrder_qsum_iff (hμ : Integrable id μ) (hν : Integrable id ν) (hρ : Integrable id ρ)
    (hm : μ.real univ = ν.real univ) (hm' : μ.real univ = ρ.real univ)
    (he : (∫ x, x ∂μ) = (∫ x, x ∂ν) + ∫ x, x ∂ρ) :
    ConvexOrder μ (qsum ν ρ) ↔
      ∀ s t, callPayoff μ (s+t) ≤ callPayoff ν s + callPayoff ρ t := by
  have hi := integrable_qsum hν hρ
  have hm'' := hm.symm.trans hm'
  have hmq := hm.trans (real_qsum ν ρ).symm
  rw [call_triangle_iff hμ hν hρ hm hm']
  simp_rw [← lorenz_qsum hν hρ hm'']
  rw [← call_le_iff_lorenz hμ hi hmq]
  exact ⟨fun h ↦ h.call_le,fun h ↦ ⟨inferInstance,inferInstance,hμ,hi,hmq,
    he.trans (integral_qsum hν hρ hm'').symm,h⟩⟩

lemma convexOrder_map_qsum {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {X Y : α → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    ConvexOrder (P.map (fun a ↦ X a + Y a)) (qsum (P.map X) (P.map Y)) := by
  have h : Integrable (fun a ↦ X a + Y a) P := hX.add hY
  rw [convexOrder_qsum_iff
    ((integrable_id_map h.aemeasurable).mpr h)
    ((integrable_id_map hX.aemeasurable).mpr hX)
    ((integrable_id_map hY.aemeasurable).mpr hY)]
  · intro s t
    have ih {X : α → ℝ} (hx : Integrable X P) (r : ℝ) :
        Integrable (fun a ↦ max (X a - r) 0) P :=
      (hx.sub (integrable_const _)).sup (integrable_const _)
    rw [callPayoff_map h.aemeasurable, callPayoff_map hX.aemeasurable,
      callPayoff_map hY.aemeasurable, ← integral_add (ih hX _) (ih hY _)]
    refine integral_mono (ih h _) ((ih hX _).add (ih hY _)) (fun a ↦ ?_)
    dsimp only
    exact max_le (by linarith [le_max_left (X a-s) 0, le_max_left (Y a-t) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  · rw [real_map_univ h.aemeasurable,real_map_univ hX.aemeasurable]
  · rw [real_map_univ h.aemeasurable,real_map_univ hY.aemeasurable]
  · rw [integral_id_map h.aemeasurable,integral_id_map hX.aemeasurable,
      integral_id_map hY.aemeasurable, integral_add hX hY]

omit [IsFiniteMeasure μ] in
lemma ConvexOrder.norm_triangle_general (h : ConvexOrder μ (qsum ν ρ))
    (hm : ν.real univ = ρ.real univ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g k : ℝ → ℝ} (cf : Continuous f) (hf : ConvexOn ℝ univ f) (hn : 0 ≤ f)
    (hg : Measurable g) (hk : Measurable k) (htri : ∀ x y, f (x+y) ≤ g x + k y) :
    eLpNorm f p μ ≤ eLpNorm g p ν + eLpNorm k p ρ := by
  apply (h.eLpNorm_le hf hn hp).trans
  have hk' : MeasurePreserving (qdown ρ) (rankMeasure (ν.real univ)) ρ := hm.symm ▸ qdown_mp ρ
  rw [qsum, eLpNorm_map_measure cf.aestronglyMeasurable (by fun_prop),
    ← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (qdown_mp ν),
    ← eLpNorm_comp_measurePreserving hk.aestronglyMeasurable hk']
  refine le_trans ?_ (eLpNorm_add_le hp)
  apply eLpNorm_mono_ae (by fun_prop)
  exact .of_forall fun r ↦ (Real.norm_of_nonneg (hn _)).trans_le
    ((htri _ _).trans (le_abs_self _))

omit [IsFiniteMeasure μ] in
lemma ConvexOrder.norm_triangle (h : ConvexOrder μ (qsum ν ρ))
    (hm : ν.real univ = ρ.real univ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm id p μ ≤ eLpNorm id p ν + eLpNorm id p ρ := by
  rw [← eLpNorm_norm id (μ := μ) (by fun_prop), ← eLpNorm_norm id (μ := ν) (by fun_prop),
    ← eLpNorm_norm id (μ := ρ) (by fun_prop)]
  exact h.norm_triangle_general hm hp continuous_norm convexOn_univ_norm
    (fun x ↦ norm_nonneg x) measurable_norm measurable_norm norm_add_le

omit [IsFiniteMeasure μ] in
lemma ConvexOrder.tail_triangle (h : ConvexOrder μ (qsum ν ρ))
    (hm : ν.real univ = ρ.real univ) {p : ℝ≥0∞} (hp : 1 ≤ p) (s t : ℝ) :
    eLpNorm (fun x ↦ max (|x| - (s+t)) 0) p μ ≤
      eLpNorm (fun x ↦ max (|x| - s) 0) p ν + eLpNorm (fun x ↦ max (|x| - t) 0) p ρ := by
  apply h.norm_triangle_general (f := fun x ↦ max (|x| - (s+t)) 0) hm hp (by fun_prop) _ (fun x ↦ le_max_right _ _)
    (by fun_prop) (by fun_prop)
  · intro x y
    exact max_le (by linarith [abs_add_le x y, le_max_left (|x|-s) 0, le_max_left (|y|-t) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  · exact (convexOn_univ_norm.add (convexOn_const (-(s+t)) convex_univ)).sup
      (convexOn_const 0 convex_univ)

end OAI.Probability.Langlands
