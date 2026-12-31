module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Lamp
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Lamp.LampStage
import OAI.NumberTheory.Langlands.UFrame.Residual
import OAI.NumberTheory.Langlands.Concave.Moreau

/-!
# No positive tube profit
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open BlochKato Assay Lab EN _root_.MeasureTheory Filter TimeGroup
open scoped Topology RealInnerProductSpace

variable {I V : Type} {G : I → Type}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : UFrame I} {E : ∀ i, Engine (B i)}
    {L : ∀ i, Lamp (E i) (A i) V}
    {S : Scene}

namespace Shaped

local notation "plans" => (fun i => Pad.plan (Lamp.pad (L i)))
local notation "charts" => (fun i => Lamp.chart (L i))

lemma sound (h : Shaped U L S) : ∀ᶠ i in U.f, (E i).Sound :=
  h.valid.choose_spec.mono fun _ hi => hi.sound

lemma loaded (h : Shaped U L S) :
    ∃ a, Loaded U E plans charts 1 a := by
  obtain ⟨C,hC⟩ := h.valid
  refine ⟨0 + 2 * |S.slope C|, h.sound, zero_lt_one, h.flat,
    hC.mono (fun _ hi => hi.plan), .of_forall (fun i => (L i).passive), ?_⟩
  obtain ⟨b,hb,hlim,-⟩ := h.flat.quiet 0
  refine ⟨_, hlim.add_const (2 * |S.slope C|), ?_⟩
  filter_upwards [hC,hb] with i hi hs
  rw [Lamp.pt]
  exact hi.loaded_slope hs

private lemma pos : ∀ᶠ t in small.f, 0 < t := small_le self_mem_nhdsWithin

variable {r a : ℝ}

private lemma dst
    (ht : Tube U E plans charts 1 (fun _ => 0) r a) (x : V) :
    Tendsto (fun z => dist (prox E plans charts 1 z.1 z.2 0)
      ((L z.2).point (z.1 • x)) / z.1)
      (zoom U).f (𝓝 (Real.sqrt (r^2 + ‖x‖^2))) := by

  have hh := ht.tubes 0 x
  simp only [Lamp.pt, dist_zero_left, smul_zero, add_zero, inner_zero_left, mul_zero, sub_zero]
    at hh
  refine hh.sqrt.congr' ?_
  rw [EventuallyEq, UFrame.eventually_prod]
  filter_upwards [pos] with t hp
  exact .of_forall fun _ => Real.sqrt_sq (div_nonneg dist_nonneg hp.le)

lemma profit (h : Shaped U L S)
    (ht : Tube U E plans charts 1 (fun _ => 0) r a) : a ≤ 0 := by
  let p (t : ℝ) (i) := prox E plans charts 1 t i 0
  let D (z : ℝ × I) (y) :=
    ((L z.2).J (p z.1 z.2) y - (L z.2).J ((L z.2).point 0) y) / z.1
  obtain ⟨C,hC⟩ := h.valid
  have hD : ∃ v ≤ 0, Tendsto (fun z : ℝ × I => ∫ y, D z y ∂S.μ (G z.2)) (zoom U).f (𝓝 v) := by
    have hr := h.rates.slide (S.slide U G)
    refine hr.orthogonal_residual (fun i y => sub_self _) pos
      (S.thick (zoom U) (fun z => G z.2)) D ?_ (dst ht) ?_
    · apply (small.eventually_prod).mpr
      refine .of_forall fun t => hC.mono fun i hi =>
        (((hi.integrable_J (p t i)).sub (hi.integrable_J ((L i).point 0))).div_const t).aestronglyMeasurable
    · intro x
      apply (small.eventually_prod).mpr
      refine pos.mono fun t hp => hC.mono fun i hi => ?_
      apply ae_restrict_of_ae
      filter_upwards [hi.lip (p t i) ((L i).point (t • x))] with y hy
      dsimp only [D, p, id]
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp, ← mul_div_assoc,
        mul_comm _ (dist ..)]
      exact div_le_div_of_nonneg_right hy hp.le
  obtain ⟨v,hv,hlim⟩ := hD
  obtain ⟨b,hb,hb0,-⟩ := h.flat.quiet 0
  have hb0' : Tendsto (fun z => b z.2) (zoom U).f (𝓝 0) := by
    intro s hs
    rw [← eventually_mem_set, eventually_map, UFrame.eventually_prod]
    exact .of_forall fun _ => hb0.eventually hs
  have hd := dst ht 0
  simp only [smul_zero] at hd
  apply le_trans _ hv
  have hlim' := (hb0'.mul hd).add hlim
  rw [zero_mul, zero_add] at hlim'
  refine le_of_tendsto_of_tendsto ht.cost hlim' ?_
  rw [EventuallyLE, UFrame.eventually_prod]
  filter_upwards [pos] with t hp
  filter_upwards [hC,hb] with i hi hs
  let := hi.sound.cone
  have hm : p t i ∈ ((E i).free (A i)).h.dom :=
    ((((E i).obj (L i).pad.plan).mix 1 1).prox_mem hp _).1
  have hfree : ((E i).free (A i)).h (p t i) - ((E i).free (A i)).h ((L i).point 0)
      ≤ b i * dist (p t i) ((L i).point 0) := by
    rw [dist_comm]
    exact (hi.free_horizontal hs).le hm
  dsimp only [cost, D]
  rw [Lamp.pt, hi.horizontal, hi.horizontal, integral_div,
    integral_sub (hi.integrable_J _) (hi.integrable_J _), add_sub_add_comm, add_div,
    ← mul_div_assoc]
  exact add_le_add_left (div_le_div_of_nonneg_right hfree hp.le) _

end Shaped
end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
