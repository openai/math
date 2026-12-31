module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.ScalePrice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Muted.Fiber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Contour

/-!
# Descending and verifying boundary values of the separator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N}
variable (v : Sight B.P D)
variable {L : ℝ} (I : Box L) (p : Dial B D C) (M : ℝ)
open Polarize

lemma peak_congr {f g : ℝ → ℝ} (e : EqOn f g (Icc 0 1)) {x y : ℝ}
    (hf : Peak f x y) : Peak g x y where
  mem := hf.mem
  maximum hx := by
    rw [← e hx, ← e hf.mem]
    exact hf.maximum hx

lemma last_congr {f g : ℝ → ℝ} (e : EqOn f g (Icc 0 1)) (r) :
    last f r = last g r := by
  unfold last
  congr 1
  exact Set.ext (fun _ => ⟨peak_congr e, peak_congr e.symm⟩)

variable [GermSpecAPI] [TangentAPI]

lemma contour_fiber {H : Type} [Group H] [TopologicalSpace H]
    (q : G →ₜ* H) (h : Muted q p) (r)
    (z z' : TimeGroup G) (eq : TimeGroup.map q z = TimeGroup.map q z') :
    contour I v (setSeed I p M) r z = contour I v (setSeed I p M) r z' := by
  have fst : z.1 = z'.1 := (congrArg Prod.fst eq :)
  have run : fullRun I z = fullRun I z' := by
    simp [fullRun, scale, fst]
  have computes : EqOn (path I v (setSeed I p M) z [])
      (path I v (setSeed I p M) z' []) (Icc 0 1) := by
    rw [path, path, run]
    exact fun x hx => h.curve v _ _ eq (run_pos I z') hx
  have iff' : z ∈ field I ↔ z' ∈ field I := by simp only [field, mem_ofPred, fst]
  rw [contour]
  by_cases hz : z ∈ field I
  · rw [indicator_of_mem hz, indicator_of_mem (iff'.mp hz)]
    simp only [peel, last_congr computes]
  · rw [indicator_of_notMem hz, indicator_of_notMem (iff'.not.mp hz)]

variable {H : Type} [Group H] [TopologicalSpace H]
    [MeasurableSpace H]
    [BorelSpace H] [CompactSpace H]
variable [T2Space H]

variable [SlopeTensor B.R] (hc : (B.R.ofN C).rank = 1)
include hc

lemma pick {η a : ℝ} (hM : 0 < M)
    {q : G →ₜ* H} (hq : Function.Surjective q) (h : Muted q p)
    {F U : Set H}
    (band : BandPass (q ⁻¹' Uᶜ) (q ⁻¹' F) a p v M η)
    (len : I.band.len ≤ η) {r} (hr : r ∈ Ioo a (2*a)) :
    ∃ f : Profile H, LowerSemicontinuous f.toFun ∧ f ≤ I.profile ∧
      (∀ z, f (TimeGroup.map q z) = contour I v (setSeed I p M) r z) ∧
      I.interiorBar F ≤ f.toFun ∧ f.toFun ≤ I.interiorBar U := by
  obtain ⟨f, lsc, fit, eq⟩ :=
    (contour_sketch I v _ hc r).descend hq (contour_fiber v I p M q h r)
  refine ⟨f, lsc, fit, eq, ?_⟩
  suffices ∀ z, I.interiorBar F z ≤ f z ∧ f z ≤ I.interiorBar U z from
    ⟨fun z => (this z).1, fun z => (this z).2⟩
  intro w
  obtain ⟨z,rfl⟩ := onto_map hq w
  rw [eq, contour, Box.interiorBar, Box.interiorBar]
  by_cases hz : z ∈ field I
  swap
  · rw [indicator_of_notMem hz, indicator_of_notMem, indicator_of_notMem]
    · exact ⟨le_rfl, le_rfl⟩
    all_goals exact fun mem => hz mem.1
  have near : |z.1.toAdd - (center I).toAdd| < η := by
    refine lt_of_lt_of_le ?_ len
    change |z.1.toAdd - I.band.lo| < _
    rw [abs_of_pos (sub_pos.mpr hz.1)]
    exact sub_lt_sub_right hz.2 _
  obtain ⟨hi, lo⟩ := band _ (boost I M) z near _ (run_pos I z) (by
    rw [exp_boost I hM, mul_assoc, fullRun])
  rw [indicator_of_mem hz]
  have pk := peel_peak I v (setSeed I p M) hc r z
  constructor
  · by_cases hF : q z.2 ∈ F
    · have zero := le_antisymm ((lo hF).anti' pk hr.1) pk.mem.1
      rw [indicator_of_mem, zero, sub_zero, one_mul]
      exact ⟨hz, hF⟩
    · rw [indicator_of_notMem]
      · exact mul_nonneg (sub_nonneg.mpr pk.mem.2) I.pos.le
      exact fun mem => hF mem.2
  · by_cases hU : q z.2 ∈ U
    · rw [indicator_of_mem]
      · exact mul_le_of_le_one_left I.pos.le (sub_le_self _ pk.mem.1)
      exact ⟨hz, hU⟩
    · have one := le_antisymm pk.mem.2 (pk.anti' (hi hU) hr.2)
      rw [indicator_of_notMem, one, sub_self, zero_mul]
      exact fun mem => hU mem.2

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
