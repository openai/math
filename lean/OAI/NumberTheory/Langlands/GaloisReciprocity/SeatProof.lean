module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Have
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSpectrum
import OAI.NumberTheory.Langlands.Profile.Weight

/-! Genuine backdrop supply, given slab law. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open MeasureTheory.Langlands

open _root_.MeasureTheory _root_.Filter ArithmeticIntersections FundamentalCurve
open scoped ENNReal

private theorem orbital {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {μ : Measure G} [IsProbabilityMeasure μ]
    (hc : IsCentralMeasure μ) (x : G) (hx : ∀ᵐ y ∂μ, IsConj x y) :
    μ = (haarProb G).map (fun g ↦ g * x * g⁻¹) := by
  have eq (f : G → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ y, f y ∂μ = ∫⁻ g, f (g * x * g⁻¹) ∂haarProb G := by
    have h₁ (g : G) : (∫⁻ y, f (g * y * g⁻¹) ∂μ) = ∫⁻ y, f y ∂μ := by
      conv_rhs => rw [← hc.map_eq g, lintegral_map hf (by fun_prop)]
    have h₂ : (fun y ↦ ∫⁻ g, f (g * y * g⁻¹) ∂haarProb G)
        =ᵐ[μ] (fun _ ↦ ∫⁻ g, f (g * x * g⁻¹) ∂haarProb G) := by
      filter_upwards [hx] with y hy
      obtain ⟨a, rfl⟩ := isConj_iff.mp hy
      simpa [mul_assoc] using lintegral_mul_right_eq_self (μ := haarProb G)
        (fun g ↦ f (g * x * g⁻¹)) a
    have h₃ := lintegral_lintegral_swap (μ := haarProb G) (ν := μ)
      (f := fun g y ↦ f (g * y * g⁻¹)) (by fun_prop)
    rw [lintegral_congr_ae h₂] at h₃
    simpa [h₁] using h₃
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop)]
  exact eq f hf

namespace Backdrop

variable [HaveTapeTransfer] [ModesTheory.{0}]
    {B : Base} [Arith.Ambient B.R] {T : Tower B}

theorem seat_height_eq (c : Backdrop T) (A : T.Atlas) [A.Valid] [A.Unit]
    (F : Profile c.sky.G) {w : ℝ} (hw : F.mass < w) :
    -((c.seat A).t.T w).d ((c.seat A).l.kernel w F) =
      (c.sky.energy F : EReal) + ↑((w - F.mass) * F.moment : ℝ) := by
  have h0 := F.mass_nonneg.trans hw.le
  have hpos := mul_nonneg (sub_nonneg.mpr hw.le) F.moment_nonneg
  let l : A.tape.Label c.q.G := A.proj (.lie c.q)
  have hp : l.Phase (T.motion c.q) := A.phase c.q
  have h : l.source.height w F = ENNReal.ofReal ((w - F.mass) * F.moment) + c.sky.energy F :=
    hp.mode_height F w hw
  rw [KernelSource.height_of_nonneg _ h0, show l.source.mult = 1 from A.mult,
      ENNReal.ofReal_one, div_one] at h
  have h' := congrArg (fun x : ℝ≥0∞ ↦ (x : EReal)) h
  rw [EReal.coe_toENNReal, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
    max_eq_left hpos, add_comm] at h'
  · exact h'
  · exact EReal.neg_nonneg.mpr ((A.tapeValid.neutral h0).nonpos _)

theorem genuine_of_slabLaw [B.Valid] [T.Valid] [HaveRestoration] (c : Backdrop T)
    (slab : c.sky.SlabLaw)
    (hm : c.m = T.restored c.q) (hco : ∀ᶠ p in Filter.cofinite, c.good p)
    (hg : ∀ p, c.good p → c.q.Good p)
    (hf : ∀ p, c.good p → IsConj (c.frob p) (c.q.stageFrob p)) : c.Genuine := by
  have hl : c.m.IsLevel := hm.symm ▸ T.restored_isLevel c.q
  have hr {p} (hp : c.good p) : p ∈ c.m.retained := by
    rw [hm]
    exact hg p hp
  have hc {p} (hp : c.good p) (e) : IsConj (c.m.h p e) (c.frob p) := by
    rw [hm, T.restored_h c.q (hg p hp)]
    exact ((hf p hp).trans ((hg p hp).isConj_stageFrob (T.rational_primePt p e))).symm
  have horb {p} (hp : c.good p) :
      c.m.law p = (haarProb c.q.G).map (fun g ↦ g * c.frob p * g⁻¹) := by
    have := hl.spectrum.prob p
    refine orbital (hl.spectrum.central p (not_not.mpr (hr hp))) _ ?_
    have h := hl.continuous_h p (hr hp)
    have hmem : ∀ᵐ y ∂c.m.law p, y ∈ Set.range (c.m.h p) := by
      rw [c.m.law_eq_map p h.aemeasurable]
      exact (ae_map_iff h.aemeasurable (isCompact_range h).measurableSet).mpr
        (Eventually.of_forall fun _ ↦ Set.mem_range_self _)
    filter_upwards [hmem]
    rintro _ ⟨e,rfl⟩
    exact (hc hp e).symm
  refine {
    cofinite := hco
    level := hl
    proj := hm.symm ▸ T.proj_restored c.q
    retained := hr
    law := horb
    conj := hc
    retained_ext := hm.symm ▸ T.motion_retained_subset c.q
    h_ext := by rw [hm]; exact fun hp ↦ T.restored_h_eq_motion c.q hp
    seat_valid := ?_
    seat_height := c.seat_height_eq
    slabLaw := slab
    eq_restored := hm }
  intro A _ _
  refine {
    phase := ?_
    full := A.full
    mult := A.mult
    retained := hr
    law := horb
    height := fun F _ _ hw ↦ c.seat_height_eq A F hw }
  change (A.label.post c.q.proj).Phase c.m
  rw [hm]
  exact T.restored_phase _ (A.phase c.q) A.full A.uses

end Backdrop
end OAI.NumberTheory.Langlands.GaloisReciprocity
