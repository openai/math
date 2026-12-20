module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Density

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped Pointwise

/-- An open subgroup ("integral on the tail"), and a projection ("to the head"). -/
structure Zone (V : Subgroup G) (π : G →* H) : Prop where
  op : IsOpen (V : Set G)
  cont : Continuous π
  compact : IsCompact {x ∈ V | π x = 1}
  split : ∃ i : H → G, Continuous i ∧ ∀ y, i y ∈ V ∧ π (i y) = y

namespace Zone

variable {V : Subgroup G} {π : G →* H} (z : Zone V π)
include z

theorem surj (y) : ∃ x ∈ V, π x = y := by
  obtain ⟨_,_,h⟩ := z.split; exact ⟨_,h y⟩

variable [IsTopologicalGroup G]

theorem precompact {K} (k : IsCompact K) : IsCompact ((V : Set G) ∩ π ⁻¹' K) := by
  obtain ⟨i,c,h⟩ := z.split
  have eq : (V : Set G) ∩ π ⁻¹' K = {x ∈ V | π x = 1} * (i '' K) := by
    ext x
    constructor
    · rintro ⟨xv,xk⟩
      exact ⟨x * (i (π x))⁻¹, ⟨V.mul_mem xv (V.inv_mem (h _).1), by simp [(h _).2]⟩,
        _, mem_image_of_mem _ (show π x ∈ K from xk), inv_mul_cancel_right ..⟩
    · rintro ⟨x,⟨xv,xk⟩,_,⟨y,yk,rfl⟩,rfl⟩
      exact ⟨V.mul_mem xv (h y).1, by simpa [xk,(h y).2]⟩
  rw [eq]; exact z.compact.mul (k.image c)

theorem lift [T2Space G] (f : C_c(H, ℂ)) :
    ∃ g : C_c(G, ℂ), Function.support g ⊆ (V : Set G) ∧ ∀ x ∈ V, g x = f (π x) := by
  obtain ⟨g,e,s⟩ := Fog.extend z.op (f.continuous.comp z.cont).continuousOn
    (z.precompact f.hasCompactSupport.isCompact) inter_subset_left
    (fun _ xv h => ⟨xv,subset_tsupport _ h⟩)
  exact ⟨g,fun x h => (s (subset_tsupport _ h)).1,fun x xv => e xv⟩

omit [IsTopologicalGroup G] in
theorem descend [T2Space H] (g : C_c(G, ℂ))
    (inv : ∀ a ∈ V, π a = 1 → ∀ x, g (x*a) = g x) :
    ∃ f : C_c(H, ℂ), ∀ x ∈ V, g x = f (π x) := by
  obtain ⟨i,c,h⟩ := z.split
  have eq (x) (xv : x ∈ V) : g (i (π x)) = g x := by
    simpa using inv _ (V.mul_mem (V.inv_mem xv) (h (π x)).1) (by simp [(h _).2]) x
  refine ⟨⟨⟨_,g.continuous.comp c⟩,HasCompactSupport.of_support_subset_isCompact
    (g.hasCompactSupport.isCompact.image z.cont)
    (fun y hy => ⟨i y,subset_tsupport _ hy,(h y).2⟩)⟩,
    fun x xv => (eq x xv).symm⟩

variable [MeasurableSpace G] [MeasurableSpace H]

def projMeasure (V : Subgroup G) (π : G →* H) (μ : Measure G) : Measure H :=
  Measure.map π (μ.restrict (V : Set G))

variable [BorelSpace G] [BorelSpace H] (μ : Measure G)

omit [IsTopologicalGroup G] in
theorem integral {g : G → ℂ} (sg : Function.support g ⊆ (V : Set G))
    {f} (cf : Continuous f) (eq : ∀ x ∈ V, g x = f (π x)) :
    ∫ x, g x ∂μ = ∫ y, f y ∂projMeasure V π μ := by
  rw [projMeasure, integral_map z.cont.measurable.aemeasurable cf.aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set G)) (f := g)
      (fun x hx => not_not.mp (mt (@sg x) hx))]
  exact setIntegral_congr_fun z.op.measurableSet fun x xv => eq x xv

omit [IsTopologicalGroup G] in
private theorem apply {A} (h : MeasurableSet A) :
    projMeasure V π μ A = μ ((V : Set G) ∩ π ⁻¹' A) := by
  rw [projMeasure,Measure.map_apply z.cont.measurable h,
    Measure.restrict_apply' z.op.measurableSet,inter_comm]

theorem haar [IsTopologicalGroup H] [T2Space H] [μ.IsHaarMeasure] :
    (projMeasure V π μ).IsHaarMeasure where
  lt_top_of_isCompact _ k := by
    rw [z.apply μ k.measurableSet]
    exact (z.precompact k).measure_lt_top
  open_pos A op ne := by
    obtain ⟨y,hy⟩ := ne
    obtain ⟨x,xv,rfl⟩ := z.surj y
    rw [z.apply μ op.measurableSet]
    exact ((z.op.inter (op.preimage z.cont)).measure_pos μ ⟨x,xv,hy⟩).ne'
  map_mul_left_eq_self y := by
    obtain ⟨x,xv,rfl⟩ := z.surj y
    ext A h
    rw [Measure.map_apply (measurable_const_mul _) h,
      z.apply μ (h.preimage (measurable_const_mul _)), z.apply μ h]
    conv_rhs => rw [← measure_preimage_mul μ x]
    congr 1
    ext
    simp [V.mul_mem_cancel_left xv]

end Zone

end OAI.NumberTheory.RankCircuits.LT.Geo
