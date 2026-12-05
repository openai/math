module

public import OAI.Yamabe.Manifolds.Orientation.Integral
public import OAI.Yamabe.Manifolds.Orientation.IntegralLinearity
import OAI.Yamabe.Manifolds.Form.Pullback

namespace OAI

/-! # Reduction lemmas for Stokes' theorem -/

public section

set_option maxSynthPendingDepth 8

open Set Filter Topology Function
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Stokes

universe u v a b

venues.{u, v} X E

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- A C¹ form on the domain with support in a given compact. -/
structure CompactForm (s K : Set X) (ω : Form X V n) : Prop where
  smoothOn : ((1 : VectorBundle X V).forms n).SmoothSectionOn 1 ω s
  compact : IsCompact K
  subset_domain : K ⊆ s
  zero_off : ∀ x ∈ s, x ∉ K → ω x = 0

variable {o : Orientation X} {s K : Set X} {ω : Form X V n}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem CompactForm.of_support (h : ((1 : VectorBundle X V).forms n).SmoothSection 1 ω)
    (hc : HasCompactSupport ω) : CompactForm univ (tsupport ω) ω :=
  ⟨fun x _ => h x, hc, subset_univ _, fun _ _ hx => image_eq_zero_of_notMem_tsupport hx⟩

variable (h : CompactForm s K ω)

include h

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem CompactForm.cut {χ : X → ℝ} (hc : SmoothOn 1 χ s) :
    CompactForm s (K ∩ tsupport χ) (fun x => χ x • ω x) := by
  refine ⟨h.smoothOn.smul hc, h.compact.inter_right (isClosed_tsupport _),
    inter_subset_left.trans h.subset_domain, fun x hx hn => ?_⟩
  by_cases hk : x ∈ K
  · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport χ from fun hm => hn ⟨hk, hm⟩),
      zero_smul]
  · rw [h.zero_off x hx hk, smul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace
    X] [BorelSpace X] [Unparameterized X] in
theorem CompactForm.exteriorDerivative_supp {x : X} (hx : x ∈ s) (hn : x ∉ K) :
    exteriorDerivativeWithin ω s x = 0 := by
  refine (exteriorDerivativeWithin_congr hx ?_).trans (exteriorDerivativeWithin_zero _ _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (h.compact.isClosed.isOpen_compl.mem_nhds hn)] with y hy hy'
  exact h.zero_off y hy hy'

theorem CompactForm.intable_exteriorDerivative
    (hx : Module.finrank ℝ E = n + 1) (ho : o.RegularOn s) (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s) :
    o.IntegrableForm s (exteriorDerivativeWithin ω s) :=
  ho.integrableForm_of_compact hx (fun x hx => Bundle.SmoothSectionWithin.exteriorDerivativeWithin (h.smoothOn x hx) hx hs) hm h.compact h.subset_domain
    (fun _ => h.exteriorDerivative_supp)

theorem CompactForm.integralForm_split
    (hx : Module.finrank ℝ E = n + 1) (ho : o.RegularOn s) (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s)
    {χ : X → ℝ} (hc : SmoothOn 1 χ s) :
    o.integralForm s (exteriorDerivativeWithin ω s) =
      o.integralForm s (exteriorDerivativeWithin (fun x => χ x • ω x) s) +
        o.integralForm s (exteriorDerivativeWithin (fun x => (1 - χ x) • ω x) s) := by
  have h₁ := h.cut hc
  have h₂ := h.cut (show SmoothOn 1 (fun x => 1 - χ x) s from smoothOn_const.sub hc)
  rw [← Orientation.integralForm_add (h₁.intable_exteriorDerivative hx ho hs hm) (h₂.intable_exteriorDerivative hx ho hs hm)]
  apply o.integralForm_congr_form hm
  intro x hx
  rw [Pi.add_apply, ← exteriorDerivativeWithin_add hx hs (h₁.smoothOn x hx) (h₂.smoothOn x hx)]
  simp only [← add_smul, add_sub_cancel, one_smul]

omit [FiniteDimensional ℝ E] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X]
    [Unparameterized X] in
theorem CompactForm.shrink {t : Set X} (ht : UniqueDiffOnLeaves t) (hts : t ⊆ s) (hkt : K ⊆ t)
    (hm : MeasurableSet s) (htm : MeasurableSet t) :
    o.integralForm s (exteriorDerivativeWithin ω s) = o.integralForm t (exteriorDerivativeWithin ω t) := by
  rw [← o.integralForm_subset_of_zero hm hts (fun _ hx => h.exteriorDerivative_supp hx.1 (mt (@hkt _) hx.2))]
  exact o.integralForm_congr_form htm fun x hx => (exteriorDerivativeWithin_subset hx ht hts (h.smoothOn x (hts hx))).symm

venues.{a, b} Y F

theorem CompactForm.transport
    (hx : Module.finrank ℝ E = n + 1) (hy : Module.finrank ℝ F = n + 1)
    (hm : MeasurableSet s)
    {p : Orientation Y} {t : Set Y} (ht : UniqueDiffOnLeaves t) (htm : MeasurableSet t)
    {f : Y → X} (hp : p.PreservesOrientationOn o f t) (hf : SmoothOn ⊤ f t) (hi : InjOn f t)
    (hmaps : MapsTo f t s)
    {g : X → Y} (hg : ContinuousOn g K) (hg' : MapsTo g K t) (hfg : RightInvOn g f K) :
    CompactForm t (g '' K) (pullFormWithin f t ω) ∧
      o.integralForm s (exteriorDerivativeWithin ω s) = p.integralForm t (exteriorDerivativeWithin (pullFormWithin f t ω) t) := by
  constructor
  · refine ⟨(fun y hy =>
      (h.smoothOn _ (hmaps hy)).pullFormWithin hy ht ((hf y hy).of_le le_top) hmaps),
      h.compact.image_of_continuousOn hg,
      hg'.image_subset, fun y hy hn => ?_⟩
    have hk : f y ∉ K := fun hk => hn ⟨_, hk, hi (hg' hk) hy (hfg hk)⟩
    rw [pullFormWithin, h.zero_off _ (hmaps hy) hk, Alternating.pull_zero]
  · have hz : ∀ x ∈ s \ (f '' t), exteriorDerivativeWithin ω s x = 0 :=
      fun x hx => h.exteriorDerivative_supp hx.1 fun hk => hx.2 ⟨_, hg' hk, hfg hk⟩
    rw [← o.integralForm_subset_of_zero hm hmaps.image_subset hz,
      hp.integralForm_image hy hx ht htm (hf.of_le le_top) hi]
    apply p.integralForm_congr_form htm
    intro y hy
    exact (exteriorDerivativeWithin_pullFormWithin hy ht (h.smoothOn _ (hmaps hy)) ((hf y hy).of_le le_top) hmaps).symm

end Yamabe.Manifolds.Stokes

end

end OAI
