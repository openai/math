module

public import OAI.Yamabe.Manifolds.Density.Integral
public import OAI.Yamabe.Manifolds.Density.Frame
public import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace OAI

/-! Algebra and continuity for densities. -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

namespace Density

variable {X Y E F : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ ρ' : Density X n V} {d d' : Density X n ℝ} {σ : Density Y n V}
  {s t : Set X} {u : Set Y} {x : X} {f : X → Y}

lemma EquivariantOn.mono (h : ρ.EquivariantOn s) (ht : t ⊆ s) : ρ.EquivariantOn t := fun x hx => h x (ht hx)
lemma PositiveOn.mono (h : d.PositiveOn s) (ht : t ⊆ s) : d.PositiveOn t := fun x hx => h x (ht hx)
lemma RegularOn.mono (h : ρ.RegularOn s) (ht : t ⊆ s) : ρ.RegularOn t :=
  ⟨h.equivariant.mono ht, fun x hx e => (h.continuous x (ht hx) e).mono ht⟩

lemma EquivariantAt.pullWithin (h : σ.EquivariantAt (f x)) (s : Set X) :
    (σ.pullWithin f s).EquivariantAt x :=
  fun e => h ((diffWithin f s x).comp e)

lemma EquivariantOn.pullWithin (h : σ.EquivariantOn u) (hm : MapsTo f s u) :
    (σ.pullWithin f s).EquivariantOn s :=
  fun _ hx => (h _ (hm hx)).pullWithin _

structure RegularPositiveOn (d : Density X n ℝ) (s : Set X) : Prop extends RegularOn d s where
  positiveOn : PositiveOn d s

lemma RegularPositiveOn.mono (h : RegularPositiveOn d s) (ht : t ⊆ s) : RegularPositiveOn d t :=
  ⟨h.toRegularOn.mono ht, h.positiveOn.mono ht⟩

lemma EquivariantAt.congr (h : ρ.EquivariantAt x) (h' : ρ x = ρ' x) : ρ'.EquivariantAt x :=
  fun e A => h' ▸ h e A
lemma EquivariantOn.congr (h : ρ.EquivariantOn s) (h' : EqOn ρ ρ' s) : ρ'.EquivariantOn s :=
  fun x hx => (h x hx).congr (h' hx)

lemma RegularOn.congr (h : ρ.RegularOn s) (h' : EqOn ρ ρ' s) : ρ'.RegularOn s :=
  ⟨h.equivariant.congr h', fun x hx e => (h.continuous x hx e).congr_of_mem
    (fun _ hy => congrFun (h' hy).symm _) hx⟩

lemma ratio_congr (h : ρ x = ρ' x) (hd : d x = d' x) : ρ.ratio d x = ρ'.ratio d' x := by
  rw [ratio, ratio, h, hd]

lemma EquivariantAt.ext (h : ρ.EquivariantAt x) (h' : ρ'.EquivariantAt x)
    {e : (Fin n → ℝ) →L[ℝ] E} (he : Bijective e) (heq : ρ x e = ρ' x e) :
    ρ x = ρ' x := by
  funext b
  obtain ⟨A,rfl⟩ := factor _ he b
  rw [h, h', heq]

lemma EquivariantAt.ratio_eq (h : ρ.EquivariantAt x) (hd : d.EquivariantAt x)
    {e : (Fin n → ℝ) →L[ℝ] E} (he : Bijective e) :
    ρ.ratio d x = (d x e)⁻¹ • ρ x e := by
  let : FiniteDimensional ℝ E := .of_surjective e.toLinearMap he.surjective
  have h0 := someFrame_bijective ((frameEquiv e he).symm.toLinearEquiv.finrank_eq.trans
    (Module.finrank_fin_fun ℝ))
  obtain ⟨A,ha,rfl⟩ := factor_det _ h0 he
  rw [hd, h, smul_eq_mul, mul_inv_rev, ←smul_smul, inv_smul_smul₀ (abs_ne_zero.mpr ha)]
  rfl

section
variable [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = n)
include hn

lemma RegularPositiveOn.nonneg (hd : d.RegularPositiveOn s) (hx : x ∈ s) (e) : 0 ≤ d x e := by
  obtain ⟨A,rfl⟩ := factor _ (someFrame_bijective hn) e
  rw [hd.equivariant x hx, smul_eq_mul]
  exact mul_nonneg (abs_nonneg _) (hd.positiveOn _ hx _ (someFrame_bijective hn)).le

lemma PositiveOn.some_pos (hd : d.PositiveOn s) (hx : x ∈ s) : 0 < d x (someFrame E n) :=
  hd _ hx _ (someFrame_bijective hn)

lemma PositiveOn.ratio_self (hd : d.PositiveOn s) (hx : x ∈ s) : d.ratio d x = 1 :=
  inv_mul_cancel₀ (hd.some_pos hn hx).ne'

lemma PositiveOn.ratio_pos (hd : d.PositiveOn s) (hd' : d'.PositiveOn t) (hx : x ∈ s) (hx' : x ∈ t) :
    0 < d.ratio d' x :=
  mul_pos (inv_pos.mpr (hd'.some_pos hn hx')) (hd.some_pos hn hx)

lemma PositiveOn.ratio_smul (hd : d.PositiveOn s) (hx : x ∈ s) (d' : Density X n ℝ)
    (ρ : Density X n V) :
    (d.ratio d' x) • ρ.ratio d x = ρ.ratio d' x := by
  unfold ratio
  rw [smul_eq_mul, ←smul_smul, smul_inv_smul₀ (hd.some_pos hn hx).ne']

lemma RegularPositiveOn.smul_ratio (hd : d.RegularPositiveOn s) (hx : x ∈ s)
    (h : ρ.EquivariantAt x) (e) :
    d x e • ρ.ratio d x = ρ x e := by
  obtain ⟨A,rfl⟩ := factor _ (someFrame_bijective hn) e
  rw [hd.equivariant x hx, h, ratio, smul_eq_mul, ←smul_smul, smul_inv_smul₀ (hd.positiveOn.some_pos hn hx).ne']

lemma RegularPositiveOn.ratio_pullWithin {f : Y → X} {y : Y} (hd : d.RegularPositiveOn s)
    (hx : f y ∈ s) (h : ρ.EquivariantAt (f y)) (u : Set Y) (d' : Density Y n ℝ) :
    (ρ.pullWithin f u).ratio d' y = ((d.pullWithin f u).ratio d' y) • ρ.ratio d (f y) := by
  rw [ratio, ratio, smul_eq_mul, ←smul_smul]
  simp only [pullWithin, hd.smul_ratio hn hx h]

lemma RegularOn.continuousOn_ratio (h : ρ.RegularOn s) (hd : d.RegularPositiveOn s) :
    ContinuousOn (ρ.ratio d) s := by
  intro x hx
  let e (y : X) := ((tangentBundle X).frame x y).toContinuousLinearMap.comp (someFrame E n)
  have he (y) : Bijective (e y) := ((tangentBundle X).frame x y).bijective.comp (someFrame_bijective hn)
  exact (((hd.continuous x hx _).inv₀ (hd.positiveOn x hx _ (he x)).ne').smul
    (h.continuous x hx (someFrame E n))).congr_of_mem
      (fun y hy => (h.equivariant _ hy).ratio_eq (hd.equivariant _ hy) (he y)) hx

end

lemma RegularOn.continuous_eval [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = n)
    {Z : Type*} [TopologicalSpace Z] {a : Z → (Fin n → ℝ) →L[ℝ] E}
    {p : Z → X} {b : Set Z} {z : Z}
    (h : ρ.RegularOn s) (hz : z ∈ b) (hp : ContinuousWithinAt p b z) (hm : MapsTo p b s)
    (ha : ContinuousWithinAt (fun y =>
      ((tangentBundle X).frame (p z) (p y)).symm.toContinuousLinearMap.comp (a y)) b z) :
    ContinuousWithinAt (fun y => ρ (p y) (a y)) b z := by
  let e := frameEquiv _ (someFrame_bijective hn)
  let L (y) := (tangentBundle X).frame (p z) (p y)
  let A (y) := e.symm.toContinuousLinearMap.comp
    ((L y).symm.toContinuousLinearMap.comp (a y))
  have hA : ContinuousWithinAt A b z := continuousWithinAt_const.clm_comp ha
  have hc : ContinuousWithinAt (fun y => |(A y).det|) b z :=
    ContinuousLinearMap.continuous_det.abs.continuousAt.comp_continuousWithinAt hA
  refine (hc.smul ((h.continuous _ (hm hz) e.toContinuousLinearMap).comp hp hm)).congr_of_mem
    (fun y hy => ?_) hz
  refine Eq.trans ?_ (h.equivariant _ (hm hy)
    ((L y).toContinuousLinearMap.comp e.toContinuousLinearMap) (A y))
  congr 1
  refine ContinuousLinearMap.ext (fun v => ?_)
  change (a y v) = L y (e (e.symm ((L y).symm (a y v))))
  rw [e.apply_symm_apply, (L y).apply_symm_apply]

lemma ratio_zero (d : Density X n ℝ) : ratio (0 : Density X n V) d = 0 :=
  funext fun _ => smul_zero _
lemma ratio_neg : ratio (-ρ) d = -ratio ρ d := funext fun _ => smul_neg _ _
lemma ratio_add : ratio (ρ + ρ') d = ratio ρ d + ratio ρ' d :=
  funext fun _ => smul_add _ _ _
lemma ratio_smul (c : ℝ) : ratio (c • ρ) d = c • ratio ρ d :=
  funext fun _ => smul_comm _ _ _

lemma ratio_sum {ι : Type*} (i : Finset ι) (p : ι → Density X n V) :
    ratio (∑ j ∈ i, p j) d = ∑ j ∈ i, ratio (p j) d := by
  ext; simp [ratio, Finset.sum_apply, Finset.smul_sum]

variable [MeasurableSpace X]

lemma integral_congr (hs : MeasurableSet s) (h : EqOn ρ ρ' s) :
    integral ρ s = integral ρ' s :=
  setIntegral_congr_fun hs fun _ hx => ratio_congr (h hx) rfl

lemma Integrable.congr (hi : ρ.Integrable s) (hs : MeasurableSet s) (h : EqOn ρ ρ' s) :
    ρ'.Integrable s :=
  IntegrableOn.congr_fun hi (fun _ hx => ratio_congr (h hx) rfl) hs

lemma Integrable.mono (hi : ρ.Integrable s) (ht : t ⊆ s) : ρ.Integrable t :=
  IntegrableOn.mono_set hi ht

lemma integrable_zero : Integrable (0 : Density X n V) s := by
  rw [Integrable, ratio_zero]; exact integrableOn_zero

lemma Integrable.neg (hi : ρ.Integrable s) : Integrable (-ρ) s := by
  rw [Density.Integrable, ratio_neg]; exact MeasureTheory.Integrable.neg hi

lemma Integrable.add (hi : ρ.Integrable s) (hi' : ρ'.Integrable s) :
    Integrable (ρ + ρ') s := by
  rw [Density.Integrable, ratio_add]; exact IntegrableOn.add hi hi'

lemma integral_zero : integral (0 : Density X n V) s = 0 := by
  simp [integral, ratio_zero]

lemma integral_neg : integral (-ρ) s = -integral ρ s := by
  rw [integral, ratio_neg]; exact MeasureTheory.integral_neg _

lemma integral_add (hi : ρ.Integrable s) (hi' : ρ'.Integrable s) :
    integral (ρ + ρ') s = integral ρ s + integral ρ' s := by
  rw [integral, ratio_add]; exact MeasureTheory.integral_add hi hi'

lemma integral_smul (c : ℝ) : integral (c • ρ) s = c • integral ρ s := by
  rw [integral, ratio_smul]; exact MeasureTheory.integral_smul _ _

lemma integral_sum {ι : Type*} (i : Finset ι) {p : ι → Density X n V}
    (hi : ∀ j ∈ i, (p j).Integrable s) :
    integral (∑ j ∈ i, p j) s = ∑ j ∈ i, (p j).integral s := by
  simp only [integral, ratio_sum, Finset.sum_apply]
  exact MeasureTheory.integral_finsetSum _ hi

lemma integral_empty : ρ.integral ∅ = 0 := by simp [integral]

lemma integral_union₀ (hst : AEDisjoint (referenceMeasure X n) s t) (ht : MeasurableSet t)
    (hs' : ρ.Integrable s) (ht' : ρ.Integrable t) :
    integral ρ (s ∪ t) = integral ρ s + integral ρ t :=
  setIntegral_union₀ hst ht.nullMeasurableSet hs' ht'

lemma integral_subset (ht : MeasurableSet t) (hs : s ⊆ t) (hz : EqOn ρ 0 (t \ s)) :
    integral ρ s = integral ρ t := by
  symm
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero ht.nullMeasurableSet hs
    (.of_forall fun x hx => ?_)
  rw [ratio, hz hx]
  exact smul_zero _

lemma volume_restrict_congr (hs : MeasurableSet s) (h : EqOn d d' s) :
    d.volume.restrict s = d'.volume.restrict s := by
  rw [volume, volume, restrict_withDensity hs, restrict_withDensity hs]
  apply withDensity_congr_ae
  exact (ae_restrict_mem hs).mono fun _ hx => congrArg ENNReal.ofReal (ratio_congr (h hx) rfl)

lemma volume_ac (d : Density X n ℝ) : d.volume ≪ referenceMeasure X n := by
  rw [volume]; exact withDensity_absolutelyContinuous _ _

end Density

end Yamabe.Manifolds

end

end

end OAI
