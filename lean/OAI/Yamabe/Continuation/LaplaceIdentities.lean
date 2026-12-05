module

public import OAI.Yamabe.Continuation.ConstantRank
import OAI.Yamabe.Continuation.OrbitSeparation
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.BumpExistence
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-!
# Trace medium on a venue

Sufficiency of elementary Laplacian properties; barrier construction.
-/

noncomputable section

namespace Yamabe.Continuation.ResolventProbe.Saturation

open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Laplace-operator properties used for saturation. -/
public structure LaplacianLaws (P : VectorBundle X V) (L : (X → V) → X → V) : Prop where
  regular_bundle : P.Regular ⊤
  ortho (x y : X) (u : V) : ‖P.frame x y u‖ = ‖u‖
  cnt {s} : P.SmoothSection 2 s → P.SmoothSection 0 (L s)
  add {s t x} : P.SmoothSectionAt 2 s x → P.SmoothSectionAt 2 t x → L (s + t) x = L s x + L t x
  smul {s x} : P.SmoothSectionAt 2 s x → ∀ a : ℝ, L (a • s) x = a • L s x
  congr {s t x} : P.SmoothSectionAt 2 s x → s =ᶠ[𝓝 x] t → L s x = L t x
  maximum {k : ℕ} (s : Fin k → X → V) (hs : ∀ i, P.SmoothSection 2 (s i)) (x : X)
    (hmax : ∀ y, ∑ i, ‖s i y‖ ^ 2 ≤ ∑ i, ‖s i x‖ ^ 2) :
    ∑ i, ⟪s i x, L (s i) x⟫ ≤ 0
  sq {x : X} {f : X → ℝ} (hf : SmoothAt 2 f x) (hfx : f x = 0) (hd : diff f x ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ s, P.SmoothSectionAt 2 s x → L (fun y => f y ^ 2 • s y) x = d • s x

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [BorelSpace X] [Boundaryless X]
    [CompactSpace X] in
private theorem peak {F : Set X} (hn : F.Nonempty) (hc : IsClosed F) (hp : F ≠ univ) :
    ∃ x ∈ F, ∃ f : X → ℝ, SmoothAt 2 f x ∧ f x = 0 ∧ diff f x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ F → y ≠ x → f y < 0 := by
  obtain ⟨a, ha, hg⟩ := exists_gap_point hn hc hp
  have hleft : LeftInvOn (inverseCoord a) (coord a) (chartSource a) :=
    fun _ => inverseCoord_coord_plain
  obtain ⟨x, ⟨hx, hxU⟩, p, hsm, hpx, hd, hpk⟩ :=
    euclidean_peak hc ha hg (coord a) (isOpen_chartSource a) (mem_chartSource a)
      ((RegularModel.smoothOn_coord (n := 0) a).continuousOn) hleft.injOn
  have hps : Smooth ⊤ p := smooth_iff.mpr hsm
  refine ⟨x, hx, p ∘ coord a, ((hps _).comp (smoothAt_coord hxU)).of_le le_top,
    hpx, ?_, hpk⟩
  rw [diff_comp ((hps _).of_le le_top) (smoothAt_coord hxU), diff_selfModel]
  intro he
  apply hd
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := (coordDiff a hxU).surjective u
  exact DFunLike.congr_fun he v

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [ConnectedSpace X] in
private theorem venue_partition (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (S : Finset X) (w : X → X → ℝ), (∀ y, Smooth ⊤ (w y)) ∧
    (∀ y z, 0 ≤ w y z) ∧ (∀ z, ∑ y ∈ S, w y z = 1) ∧
    (∀ y z, w y z ≠ 0 → z ∈ U y) := by
  obtain ⟨p, hsm, hsub⟩ := partitionOfUnity ⊤ U (fun x => ⟨x, hU x⟩)
  have hf := p.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  refine ⟨hf.toFinset, (fun y => p y), hsm, p.nonneg, fun z => ?_,
    fun y _ h => hsub y (subset_tsupport _ h)⟩
  rw [← p.sum_eq_one (mem_univ z)]
  symm
  exact finsum_eq_sum_of_support_subset _ (fun y hy => hf.mem_toFinset.mpr
    ⟨z, hy, mem_univ _⟩)

def sections (P : VectorBundle X V) (n : ℕ∞) : Submodule ℝ (X → V) where
  carrier := {s | P.SmoothSection n s}
  zero_mem' := Bundle.smoothSection_zero
  add_mem' h₁ h₂ := Bundle.SmoothSection.add h₁ h₂
  smul_mem' a _ h := Bundle.SmoothSection.const_smul h a

namespace LaplacianLaws

variable {P : VectorBundle X V} {L : (X → V) → X → V} (h : LaplacianLaws P L)

include h

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
    [FiniteDimensional ℝ V]

private theorem inn (x y : X) (u v : V) :
    ⟪P.frame x y u, P.frame x y v⟫ = ⟪u, v⟫ := by
  let i : V →ₗᵢ[ℝ] V := ⟨(P.frame x y).toLinearMap, h.ortho x y⟩
  exact i.inner_map_map u v

private theorem cont_inn {s t} (hs : P.SmoothSection 0 s) (ht : P.SmoothSection 0 t) :
    Continuous fun x => ⟪s x, t x⟫ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have he (y : X) : ⟪s y, t y⟫ =
      ⟪(P.frame x y).symm (s y), (P.frame x y).symm (t y)⟫ := by
    rw [← h.inn x y ((P.frame x y).symm (s y))]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [he]
  exact (hs x).smoothAt.continuousAt.inner (ht x).smoothAt.continuousAt

private theorem good_m {x : X} {f : X → ℝ} (hf : SmoothAt 2 f x) (hfx : f x = 0)
    (hd : diff f x ≠ 0) {k : ℕ} (τ : Fin k → X → V)
    (ht : ∀ i, P.SmoothSectionAt 2 (τ i) x) (hn : ∀ i, ‖τ i x‖ = 1) :
    ∃ m : ℝ, ∀ i,
      P.SmoothSectionAt 2 (fun y => liftPoly m (f y) • τ i y) x ∧
      0 < ⟪τ i x, L (fun y => liftPoly m (f y) • τ i y) x⟫ := by
  obtain ⟨d, hd, he⟩ := h.sq hf hfx hd
  let u i y := (1 + f y) • τ i y
  let w i y := f y ^ 2 • τ i y
  obtain ⟨m, hm⟩ := exists_gain (fun i => τ i x) (fun i => L (u i) x) hn hd
  refine ⟨m, fun i => ?_⟩
  have hu : P.SmoothSectionAt 2 (u i) x := (ht i).smul (smoothAt_const.add hf)
  have hw : P.SmoothSectionAt 2 (w i) x := (ht i).smul (hf.pow _)
  have hl : L (w i) x = d • τ i x := he _ (ht i)
  have ha : (fun y => liftPoly m (f y) • τ i y) = u i + m • w i := by
    funext y
    rw [liftPoly, add_smul, mul_smul]
    rfl
  rw [ha]
  refine ⟨hu.add (hw.const_smul m), ?_⟩
  rw [h.add (t := m • w i) hu (hw.const_smul m), h.smul hw, hl]
  exact hm i

end

private def toLaplacianData : LaplacianData X V where
  regularSections := sections P 2
  continuousSections := sections P 0
  reg_le := by
    intro s hs
    change P.SmoothSection 2 s at hs
    exact hs.of_le zero_le
  cont_inn := h.cont_inn
  laplacian := L
  lap_cnt := h.cnt
  lap_add hs ht := funext fun x => h.add (hs x) (ht x)
  lap_smul hs a := funext fun x => h.smul (hs x) a
  maximum_principle := h.maximum
  smooth := Smooth ⊤
  partition := venue_partition
  barrier F hn hc hp := by
    obtain ⟨x, hx, f, hf, hfx, hd, hpk⟩ := peak hn hc hp
    refine ⟨x, hx, ?_⟩
    intro k v hv c hc

    -- A frame (in the raw gauge) everywhere, regular at x
    let τ i y := P.frame x y (v i)
    have ht (i : Fin k) : P.SmoothSectionAt 2 (τ i) x :=
      Bundle.smoothSectionWithin_frame_apply smoothWithin_const
    have htx (i : Fin k) : τ i x = v i := by
      unfold τ
      rw [(h.regular_bundle x).1]
      rfl
    have ho (y : X) : Orthonormal ℝ (fun i => τ i y) := by
      constructor
      · intro i
        exact (h.ortho x y _).trans (hv.norm_eq_one i)
      · intro i j hij
        exact (h.inn x y _ _).trans (hv.inner_eq_zero hij)

    obtain ⟨m, hm⟩ := h.good_m hf hfx hd τ ht (ho x).norm_eq_one
    let p y := liftPoly m (f y)
    let u i y := p y • τ i y

    -- Cut off after choosing a good polynomial
    let S := {y | (∀ i, P.SmoothSectionAt 2 (u i) y) ∧ |p y| ≤ c ∧
      (y ∈ F → y ≠ x → |p y| < 1)}
    have hS : S ∈ 𝓝 x := by
      have hu : ∀ᶠ y in 𝓝 x, ∀ i, P.SmoothSectionAt 2 (u i) y :=
        eventually_all.mpr fun i =>
          (hm i).1.eventually (h.regular_bundle.of_le le_top x)
      have hf0 : Tendsto f (𝓝 x) (𝓝 0) := by
        rw [← hfx]; exact hf.continuousAt
      filter_upwards [hu, hpk, hf0.eventually (liftPoly_small m hc)] with y hy hy' hy''
      exact ⟨hy, hy''.1, fun hyf hyx => hy''.2 (hy' hyf hyx)⟩
    obtain ⟨χ, hχ, hsupp, he, hχb⟩ := HasSmoothBumps.bump (n := ⊤) hS
    let s i y := χ y • u i y
    let φ y := χ y * p y
    have hmagnitude y :
        |φ y| ≤ c ∧ (y ∈ F → y ≠ x → |φ y| < 1) := by
      by_cases hy : χ y = 0
      · simpa [φ, hy] using (zero_lt_one.trans hc).le
      · obtain ⟨_, hp1, hp2⟩ := hsupp (subset_tsupport _ hy)
        have hb : |φ y| ≤ |p y| := by
          rw [show φ y = χ y * p y from rfl, abs_mul, abs_of_nonneg (hχb y).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hχb y).2
        exact ⟨hb.trans hp1, fun hyf hyx => hb.trans_lt (hp2 hyf hyx)⟩

    have hs (i : Fin k) : P.SmoothSection 2 (s i) := by
      intro y
      by_cases hy : y ∈ tsupport χ
      · exact ((hsupp hy).1 i).smul ((hχ y).of_le le_top)
      · apply Bundle.smoothSectionAt_zero.congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
        change χ z = 0 at hz
        simp only [s, hz, zero_smul]

    have hsu (i : Fin k) : s i =ᶠ[𝓝 x] u i := by
      filter_upwards [he] with y hy
      simp only [s, hy, one_smul]
    have hsx (i : Fin k) : s i x = τ i x := by
      rw [(hsu i).self_of_nhds]
      simp [u, p, liftPoly, hfx]

    refine ⟨s, τ, φ, hs, ho, fun i y => (mul_smul _ _ _).symm,
      fun y => (hmagnitude y).1, fun i => (hsx i).trans (htx i),
      fun y => (hmagnitude y).2, fun i => ?_⟩
    rw [hsx, h.congr (hs i x) (hsu i)]
    exact (hm i).2

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem rank_eq {ι : Type} (s : ι → X → V) (hr : ∀ i, P.SmoothSection 2 (s i))
    (hstep : ∀ (i : ι) (ε : ℝ), 0 < ε → ∀ a : X → ℝ, Smooth ⊤ a →
      ∃ j, s j - ε • L (s j) = a • s i)
    (x y : X) :
    Module.finrank ℝ (Submodule.span ℝ (range fun i => s i x)) =
      Module.finrank ℝ (Submodule.span ℝ (range fun i => s i y)) := by
  have hs := h.toLaplacianData.saturated_span_range s hr hstep
  rw [← fiber_span_range, ← fiber_span_range]
  exact h.toLaplacianData.rank_eq hs x y

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
    [FiniteDimensional ℝ V] in
public theorem zero : L 0 = 0 := by
  funext x
  change L 0 x = 0
  simpa only [zero_smul] using h.smul (x := x) (s := 0) Bundle.smoothSectionAt_zero 0

end LaplacianLaws
end Yamabe.Continuation.ResolventProbe.Saturation

end

end OAI
