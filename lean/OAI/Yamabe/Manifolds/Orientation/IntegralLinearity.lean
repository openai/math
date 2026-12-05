module

public import OAI.Yamabe.Manifolds.Orientation.TopForms
import OAI.Yamabe.Fredholm.LinearSign
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace OAI

/-!
# Basic linearity and additivity of the integral of a form

Also orientation signs and coefficient maps.
None of this needs finite dimensionality or continuity: just
properties of the integral against a fixed reference measure.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Orientation

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {o p : Orientation X} {n : ℕ} {s t : Set X} {α β : Form X V n}

/-- The integrand against our reference measure. -/
private def val (o : Orientation X) : Form X V n →ₗ[ℝ] (X → V) where
  toFun ω := (o.density ω).ratio (Density.referenceDensity X n)
  map_add' _ _ := by
    funext x; simp [Density.ratio, density, smul_add]
  map_smul' r _ := by
    funext x; simp [Density.ratio, density, ← smul_comm r]

private theorem val_congr {x : X} (h : o x = p x) (ha : α x = β x) :
    val o α x = val p β x := by simp [val, Density.ratio, density, h, ha]

private theorem val_zero {x : X} (h : α x = 0) : val o α x = 0 := by
  rw [val_congr (β := 0) rfl h, map_zero]; rfl

private theorem val_map (o : Orientation X) (L : V →L[ℝ] W) (α : Form X V n) :
    val o (fun x => Alternating.map L (α x)) = L ∘ (val o α) := by
  funext x; simp [val, Density.ratio, density, Alternating.map]

private theorem val_smul_orien (c : ℤˣ) (o : Orientation X) (α : Form X V n) :
    val (c • o) α = ((c : ℤ) : ℝ) • val o α := by
  funext x
  simp [val, Density.ratio, density, Fredholm.LinearOrientation.sgn_smul, mul_smul,
    smul_comm (((c : ℤ) : ℝ))]

variable [MeasurableSpace X]

private theorem integrableForm_def :
    o.IntegrableForm s α ↔ IntegrableOn (val o α) s (Density.referenceMeasure X n) :=
  Iff.rfl

private theorem integralForm_def :
    o.integralForm s α = ∫ x in s, val o α x ∂(Density.referenceMeasure X n) :=
  rfl

/-! ### Linearity -/

@[simp] theorem integrableForm_zero (o : Orientation X) (s : Set X) :
    o.IntegrableForm s (0 : Form X V n) := by
  rw [integrableForm_def, map_zero]
  exact integrableOn_zero

theorem IntegrableForm.add (ha : o.IntegrableForm s α) (hb : o.IntegrableForm s β) :
    o.IntegrableForm s (α + β) := by
  rw [integrableForm_def, map_add]
  exact IntegrableOn.add ha hb

theorem IntegrableForm.neg (ha : o.IntegrableForm s α) : o.IntegrableForm s (-α) := by
  rw [integrableForm_def, map_neg]
  exact IntegrableOn.neg ha

theorem IntegrableForm.sub (ha : o.IntegrableForm s α) (hb : o.IntegrableForm s β) :
    o.IntegrableForm s (α - β) := by
  rw [integrableForm_def, map_sub]
  exact IntegrableOn.sub ha hb

theorem IntegrableForm.smul (c : ℝ) (ha : o.IntegrableForm s α) :
    o.IntegrableForm s (c • α) := by
  rw [integrableForm_def, map_smul]
  exact Integrable.smul c ha

theorem integrableForm_sum {ι : Type*} (I : Finset ι) {a : ι → Form X V n}
    (ha : ∀ i ∈ I, o.IntegrableForm s (a i)) :
    o.IntegrableForm s (∑ i ∈ I, a i) := by
  rw [integrableForm_def, map_sum]
  exact integrable_finsetSum' I ha

@[simp] theorem integralForm_zero (o : Orientation X) (s : Set X) :
    o.integralForm s (0 : Form X V n) = 0 := by
  rw [integralForm_def, map_zero]
  exact integral_zero _ _

theorem integralForm_add (ha : o.IntegrableForm s α) (hb : o.IntegrableForm s β) :
    o.integralForm s (α + β) = o.integralForm s α + o.integralForm s β := by
  rw [integralForm_def, map_add]
  exact integral_add ha hb

theorem integralForm_neg (o : Orientation X) (s : Set X) (α : Form X V n) :
    o.integralForm s (-α) = -o.integralForm s α := by
  rw [integralForm_def, map_neg]
  exact integral_neg _

theorem integralForm_sub (ha : o.IntegrableForm s α) (hb : o.IntegrableForm s β) :
    o.integralForm s (α - β) = o.integralForm s α - o.integralForm s β := by
  rw [integralForm_def, map_sub]
  exact integral_sub ha hb

theorem integralForm_smul (o : Orientation X) (s : Set X) (c : ℝ) (α : Form X V n) :
    o.integralForm s (c • α) = c • o.integralForm s α := by
  rw [integralForm_def, map_smul]
  exact integral_smul c (val o α)

theorem integralForm_sum {ι : Type*} (I : Finset ι) {a : ι → Form X V n}
    (ha : ∀ i ∈ I, o.IntegrableForm s (a i)) :
    o.integralForm s (∑ i ∈ I, a i) = ∑ i ∈ I, o.integralForm s (a i) := by
  rw [integralForm_def, map_sum]; simp only [Finset.sum_apply]
  exact integral_finsetSum I (f := fun i => val o (a i)) ha

theorem integralForm_undef (h : ¬ o.IntegrableForm s α) : o.integralForm s α = 0 :=
  integral_undef h

/-! ### Domains -/

@[simp] theorem integrableForm_empty (o : Orientation X) (α : Form X V n) :
    o.IntegrableForm ∅ α :=
  integrableOn_empty

theorem IntegrableForm.mono (ha : o.IntegrableForm s α) (h : t ⊆ s) : o.IntegrableForm t α :=
  IntegrableOn.mono_set ha h

theorem IntegrableForm.union (hs : o.IntegrableForm s α) (ht : o.IntegrableForm t α) :
    o.IntegrableForm (s ∪ t) α :=
  IntegrableOn.union hs ht

theorem integrableForm_congr_form (o : Orientation X) (hs : MeasurableSet s) (h : EqOn α β s) :
    o.IntegrableForm s α ↔ o.IntegrableForm s β :=
  integrableForm_def.trans ((integrableOn_congr_fun (fun _ hx => val_congr rfl (h hx)) hs).trans
    integrableForm_def.symm)

theorem IntegrableForm.congr (ha : o.IntegrableForm s α) (hs : MeasurableSet s) (h : EqOn α β s) :
    o.IntegrableForm s β :=
  (integrableForm_congr_form o hs h).mp ha

theorem integrableForm_congr_orien (hs : MeasurableSet s) (h : EqOn o p s) (α : Form X V n) :
    o.IntegrableForm s α ↔ p.IntegrableForm s α :=
  integrableForm_def.trans ((integrableOn_congr_fun (fun _ hx => val_congr (h hx) rfl) hs).trans
    integrableForm_def.symm)

theorem integrableForm_congr_set (o : Orientation X) (h : s =ᵐ[Density.referenceMeasure X n] t)
    (α : Form X V n) :
    o.IntegrableForm s α ↔ o.IntegrableForm t α :=
  integrableOn_congr_set_ae h

theorem IntegrableForm.of_sdiff_eq_zero (ha : o.IntegrableForm s α) (ht : MeasurableSet t)
    (h : ∀ x ∈ t \ s, α x = 0) :
    o.IntegrableForm t α := by
  rw [integrableForm_def]
  exact IntegrableOn.of_forall_sdiff_eq_zero ha ht (fun _ hx => val_zero (h _ hx))

@[simp] theorem integralForm_empty (o : Orientation X) (α : Form X V n) :
    o.integralForm ∅ α = 0 :=
  setIntegral_empty

theorem integralForm_union (hst : Disjoint s t) (htm : MeasurableSet t)
    (hs : o.IntegrableForm s α) (ht : o.IntegrableForm t α) :
    o.integralForm (s ∪ t) α = o.integralForm s α + o.integralForm t α :=
  setIntegral_union hst htm hs ht

theorem integralForm_union₀ (hst : AEDisjoint (Density.referenceMeasure X n) s t)
    (htm : NullMeasurableSet t (Density.referenceMeasure X n))
    (hs : o.IntegrableForm s α) (ht : o.IntegrableForm t α) :
    o.integralForm (s ∪ t) α = o.integralForm s α + o.integralForm t α :=
  setIntegral_union₀ hst htm hs ht

theorem integralForm_congr_form (o : Orientation X) (hs : MeasurableSet s) (h : EqOn α β s) :
    o.integralForm s α = o.integralForm s β := by
  rw [integralForm_def, integralForm_def]
  exact setIntegral_congr_fun hs (fun _ hx => val_congr rfl (h hx))

theorem integralForm_congr_orien (hs : MeasurableSet s) (h : EqOn o p s) (α : Form X V n) :
    o.integralForm s α = p.integralForm s α := by
  rw [integralForm_def, integralForm_def]
  exact setIntegral_congr_fun hs (fun _ hx => val_congr (h hx) rfl)

theorem integralForm_congr_set (o : Orientation X) (h : s =ᵐ[Density.referenceMeasure X n] t)
    (α : Form X V n) :
    o.integralForm s α = o.integralForm t α :=
  setIntegral_congr_set h

theorem integralForm_subset_of_zero (o : Orientation X) (ht : MeasurableSet t) (hst : s ⊆ t)
    (h : ∀ x ∈ t \ s, α x = 0) :
    o.integralForm s α = o.integralForm t α := by
  rw [integralForm_def, integralForm_def]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ht hst
    (fun _ hx => val_zero (h _ hx))).symm

theorem integralForm_eq_zero (o : Orientation X) (hs : MeasurableSet s) (h : ∀ x ∈ s, α x = 0) :
    o.integralForm s α = 0 := by
  rw [integralForm_congr_form o hs (β := 0) (fun x hx => h x hx), integralForm_zero]

/-! ### Orientation and coefficients -/

theorem IntegrableForm.smul_orien (c : ℤˣ) (ha : o.IntegrableForm s α) :
    (c • o).IntegrableForm s α := by
  rw [integrableForm_def, val_smul_orien]
  exact Integrable.smul _ ha

theorem integralForm_smul_orien (c : ℤˣ) (o : Orientation X) (s : Set X) (α : Form X V n) :
    (c • o).integralForm s α = (c : ℤ) • o.integralForm s α := by
  rw [integralForm_def, val_smul_orien, ← Int.cast_smul_eq_zsmul ℝ]
  exact integral_smul _ (val o α)

theorem IntegrableForm.map (L : V →L[ℝ] W) (ha : o.IntegrableForm s α) :
    o.IntegrableForm s (fun x => Alternating.map L (α x)) := by
  rw [integrableForm_def, val_map]
  exact L.integrableOn_comp ha

theorem integralForm_map [CompleteSpace V] [CompleteSpace W]
    (L : V →L[ℝ] W) (ha : o.IntegrableForm s α) :
    o.integralForm s (fun x => Alternating.map L (α x)) = L (o.integralForm s α) := by
  rw [integralForm_def, val_map]
  exact L.integral_comp_comm ha

end Yamabe.Manifolds.Orientation

end

end

end OAI
