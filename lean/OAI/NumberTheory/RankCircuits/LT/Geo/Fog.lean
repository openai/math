module

public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

namespace Fog

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem mul_integrable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (f : C_c(X, ℂ)) {g} (hg : Continuous g) :
    Integrable (fun x => f x * g x) μ :=
  (f.continuous.mul hg).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

/-- Retain source with compact cutoff; extend by zero. -/
theorem extend [T2Space X] {s K : Set X} (hs : IsOpen s) {f : X → ℂ}
    (hc : ContinuousOn f s) (hK : IsCompact K) (hsub : K ⊆ s)
    (hf : ∀ x ∈ s, f x ≠ 0 → x ∈ K) :
    ∃ g : C_c(X, ℂ), EqOn g f s ∧ tsupport g ⊆ K := by
  have he : Function.support (s.indicator f) ⊆ K := by simpa [subset_def]
  have ct : Continuous (s.indicator f) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ s
    · exact (hc.continuousAt (hs.mem_nhds hx)).congr
        ((hs.eventually_mem hx).mono fun y hy => (indicator_of_mem hy _).symm)
    · exact (continuousAt_const (y := (0 : ℂ))).congr
        ((hK.isClosed.isOpen_compl.eventually_mem (mt (@hsub x) hx)).mono fun y hy =>
          (not_not.mp (mt (@he y) hy)).symm)
  exact ⟨⟨⟨_,ct⟩,HasCompactSupport.of_support_subset_isCompact hK he⟩,
    fun _ hx => indicator_of_mem hx _, closure_minimal he hK.isClosed⟩

def slice [T2Space Y] (b : C_c(X × Y, ℂ)) (x : X) : C_c(Y, ℂ) :=
  ⟨⟨fun y => b (x,y), by fun_prop⟩,
    HasCompactSupport.of_support_subset_isCompact
      (b.hasCompactSupport.isCompact.image continuous_snd)
      (fun _ h => ⟨(x,_), subset_tsupport _ h, rfl⟩)⟩

theorem marginal [T2Space X] [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasureOnCompacts μ] (b : C_c(X × Y, ℂ)) :
    ∃ D : C_c(X, ℂ), (∀ x, D x = ∫ y, b (x,y) ∂μ) ∧ tsupport D ⊆ Prod.fst '' tsupport b := by
  have hk := b.hasCompactSupport.isCompact
  let d x := ∫ y, b (x,y) ∂μ
  have dc : Continuous d :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support (hk.image continuous_snd)
      b.continuous.continuousOn fun x y _ hy =>
        not_not.mp fun h => hy ⟨(x,y), subset_tsupport _ h, rfl⟩)
  have ds : Function.support d ⊆ Prod.fst '' tsupport b := by
    intro x hx
    by_contra h
    have l (y) : b (x,y) = 0 := not_not.mp fun hy => h ⟨(x,y), subset_tsupport _ hy, rfl⟩
    exact hx (by simp [d,l])
  have k := hk.image continuous_fst
  exact ⟨⟨⟨d, dc⟩,HasCompactSupport.of_support_subset_isCompact k ds⟩, fun _ => rfl,
    closure_minimal ds k.isClosed⟩

theorem induction [T2Space X] [LocallyCompactSpace X] {P : C_c(X, ℂ) → Prop}
    (zero : P 0) (add : ∀ {f g}, P f → P g → P (f+g))
    (loc : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ f : C_c(X, ℂ), tsupport f ⊆ U → P f)
    (f : C_c(X, ℂ)) : P f := by
  suffices ∃ w : C_c(X, ℂ), (∀ x ∈ tsupport f, w x = 1) ∧ ∀ g, P (g*w) by
    obtain ⟨w,hw,h⟩ := this
    have e : f*w = f := by
      ext x
      by_cases hx : f x = 0
      · simp [hx]
      · simp [hw x (subset_tsupport _ hx)]
    exact e ▸ h f
  refine f.hasCompactSupport.isCompact.induction_on ⟨0, by simp [zero]⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨w,hw,a⟩
    exact ⟨w, fun x hx => hw x (h hx), a⟩
  · rintro _ _ ⟨v,hv,a⟩ ⟨w,hw,b⟩
    refine ⟨v+(w-v*w), ?_, fun g => ?_⟩
    · rintro x (h|h)
      · simp [hv x h]
      · simp [hw x h]
    · rw [mul_add, mul_sub, ← mul_assoc, ← sub_mul]
      exact add (a _) (b _)
  intro x _
  obtain ⟨U,hU,h⟩ := loc x
  obtain ⟨K,k,xK,sub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨w,e,kw,sw,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k isOpen_interior sub
  let w' : C_c(X, ℂ) :=
    ⟨⟨fun x => w x, by fun_prop⟩, HasCompactSupport.comp_left (f := w) kw Complex.ofReal_zero⟩
  have s : tsupport w' ⊆ U := (tsupport_comp_subset Complex.ofReal_zero w).trans
    (sw.trans interior_subset)
  exact ⟨K, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp xK), w',
    fun y hy => (congrArg Complex.ofReal (e hy)).trans Complex.ofReal_one,
    fun g => h _ (tsupport_mul_subset_right.trans s)⟩

end Fog

end OAI.NumberTheory.RankCircuits.LT.Geo
