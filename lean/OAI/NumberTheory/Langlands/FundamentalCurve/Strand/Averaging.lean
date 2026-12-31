module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Folds

/-! Uniqueness of invariant finite measure over compact quotient. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open _root_.MeasureTheory Topology Set
open scoped ENNReal

variable {X Y G : Type*}
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

lemma invariant_unique [ContinuousMul G]
    {q : X → Y} (p : IsQuotientMap q) (H : Measure G) [IsProbabilityMeasure H]
    [H.IsMulRightInvariant] [H.Regular]
    (f : G → X → X) (cont : Continuous (Function.uncurry f))
    (mul : ∀ g h x, f (g*h) x = f g (f h x))
    (fiber : ∀ x z, q x = q z → ∃ g, f g x = z)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (m : ∀ g, μ.map (f g) = μ) (n : ∀ g, ν.map (f g) = ν)
    (e : μ.map q = ν.map q) : μ = ν := by
  suffices ∀ U : Set X, IsOpen U → μ U = ν U from
    ext_of_generate_finite _ BorelSpace.measurable_eq
      isPiSystem_isOpen this (this _ isOpen_univ)
  intro U ho
  let A (x : X) := (f · x) ⁻¹' U
  have a (x) : IsOpen (A x) := ho.preimage (cont.comp (continuous_id.prodMk continuous_const))
  have er (g x) : H (A (f g x)) = H (A x) := by
    have : A (f g x) = (· * g) ⁻¹' (A x) := by ext; simp [A,mul]
    rw [this]
    exact (measurePreserving_mul_right H g).measure_preimage
      (a x).measurableSet.nullMeasurableSet
  choose r s using p.surjective
  let R (y : Y) := H (A (r y))
  have eq (x) : R (q x) = H (A x) := by
    obtain ⟨g,t⟩ := fiber _ _ (s (q x)).symm
    unfold R
    exact t ▸ er g x
  have u := ho.preimage cont
  have lsc : LowerSemicontinuous R := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro b
    refine p.isOpen_preimage.mp (isOpen_iff_mem_nhds.mpr ?_)
    intro x hx
    obtain ⟨K,hk,k,t⟩ := (a x).exists_lt_isCompact (show b < H (A x) from eq x ▸ hx)
    obtain ⟨_,V,_,o,i,j,sub⟩ := generalized_tube_lemma k (isCompact_singleton (x := x)) u
      (by rintro ⟨g,_⟩ ⟨hg,rfl : _ = _⟩; exact hk hg)
    filter_upwards [o.mem_nhds (j (mem_singleton x))] with z hz
    exact show b < R (q z) from (t.trans_le
      (measure_mono (show K ⊆ A z from fun g h => @sub (g,z) ⟨i h,hz⟩))).trans_eq (eq z).symm
  have form (D : Measure X) [IsFiniteMeasure D] (d : ∀ g, D.map (f g) = D) :
      (∫⁻ y, R y ∂(D.map q)) = D U := by
    rw [lintegral_map lsc.measurable p.continuous.measurable]
    simp_rw [eq]
    change (∫⁻ x, H ((fun g => (g,x)) ⁻¹' (Function.uncurry f ⁻¹' U)) ∂D) = _
    rw [← Measure.prod_apply_symm u.measurableSet, Measure.prod_apply u.measurableSet]
    have eg (g) : D (Prod.mk g ⁻¹' (Function.uncurry f ⁻¹' U)) = D U :=
      (Measure.map_apply
        (cont.comp (continuous_const.prodMk continuous_id)).measurable ho.measurableSet).symm.trans
        (congrArg (· U) (d g))
    simp [eg]
  rw [← form μ m, e, form ν n]

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
