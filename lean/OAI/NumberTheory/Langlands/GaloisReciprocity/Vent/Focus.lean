module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Lamp.LampStage

/-!
# Reducing rate estimates to coherent spot estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open BlochKato Assay _root_.MeasureTheory Filter TimeGroup
open scoped Topology RealInnerProductSpace

variable {I V : Type} {G : I → Type}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : UFrame I} {E : ∀ i, Engine (B i)}
    (L : ∀ i, Lamp (E i) (A i) V)

def spend (x : V) (i : I) (z : TimeGroup (G i)) :=
  (L i).J ((L i).point x) z - (L i).J ((L i).point 0) z

def Focus (w : U.Spot (fun i => kappa (G i))) : Prop :=
  ∃ (j : V → ℝ) (v : V),
    (∀ x, Tendsto (fun z => spend L x z.1 z.2) w.f (𝓝 (j x))) ∧
    Tendsto (fun z => (L z.1).glow z.2) w.f (𝓝 v) ∧
    (∀ x, ConcaveOn ℝ Set.univ (fun a : ℝ => j (a • x))) ∧
    ∀ x, HasDerivAt (fun a : ℝ => j (a • x)) ⟪v,x⟫ 0

variable {L} {S : Scene} {C : ℝ} (h : ∀ᶠ i in U.f, (L i).Valid S C)
include h

omit [InnerProductSpace ℝ V] in
private lemma spend_tame (x : V)
    {d : ℝ} (hd : ∀ᶠ i in U.f, dist ((L i).point x) ((L i).point 0) ≤ d) :
    U.Tame (fun i => kappa (G i)) (spend L x) where
  compact := by
    refine ⟨_, isCompact_Icc (a := -(d*C)) (b := d*C), ?_⟩
    filter_upwards [h, hd] with i hi hid
    filter_upwards [hi.lip ((L i).point x) ((L i).point 0)] with z hz
    exact abs_le.mp (hz.trans (mul_le_mul hid (hi.bound z) (norm_nonneg _) (dist_nonneg.trans hid)))
  meas := by
    filter_upwards [h] with i hi
    exact ((hi.entry.rel.meas ((L i).point x)).sub
      (hi.entry.rel.meas ((L i).point 0))).aestronglyMeasurable

private lemma focus_zero (w : U.Spot (fun i => kappa (G i)))
    (hz : ∀ᶠ z in w.f, (L z.1).glow z.2 = 0) : Focus L w := by
  refine ⟨fun _ => 0, 0, ?_, tendsto_const_nhds.congr' (EventuallyEq.symm hz),
    fun _ => concaveOn_const _ convex_univ, ?_⟩
  · intro x
    apply tendsto_const_nhds.congr'
    have e : ∀ᶠ z in w.f, (L z.1).glow z.2 = 0 → 0 = spend L x z.1 z.2 := by
      apply w.of_ae
      filter_upwards [h] with i hi
      filter_upwards [hi.lip ((L i).point x) ((L i).point 0)] with y hy
      intro (h : (L i).glow y = 0)
      rw [h, norm_zero, mul_zero, abs_nonpos_iff] at hy
      exact hy.symm
    filter_upwards [e, hz] with _ hi hz using hi hz
  · intro x
    rw [inner_zero_left]
    exact hasDerivAt_const ..

theorem shaped_of_focus [FiniteDimensional ℝ V]
    (hf : Flat U E (fun i => (L i).chart))
    (hd : ∀ x, ∃ d, ∀ᶠ i in U.f, dist ((L i).point x) ((L i).point 0) ≤ d)
    (hm : ∀ᶠ i in U.f, AEStronglyMeasurable (L i).glow (kappa (G i)))
    (hp : ∀ w : U.Spot (fun i => kappa (G i)),
      (∀ᶠ z in w.f, (L z.1).glow z.2 ≠ 0) → Focus L w) :
    Shaped U L S := by
  have key (w : U.Spot (fun i => kappa (G i))) (x : V) :
      let f := fun a : ℝ => w.eval (spend L (a • x))
      ConcaveOn ℝ Set.univ f ∧ HasDerivAt f ⟪w.eval (fun i => (L i).glow), x⟫ 0 := by
    have hw : Focus L w := by
      by_cases hz : ∀ᶠ z in w.f, (L z.1).glow z.2 = 0
      · exact focus_zero h w hz
      · exact hp w (Ultrafilter.eventually_not.mpr hz)
    obtain ⟨j, v, hj, hv, hc, hd⟩ := hw
    have e (x) : w.eval (spend L x) = j x := w.eval_eq (hj x)
    simp only [e]
    rw [w.eval_eq hv]
    exact ⟨hc x, hd x⟩
  refine ⟨⟨_, h⟩, hf, ⟨fun x => spend_tame h x (hd x).choose_spec, ⟨?_, hm⟩,
    fun w x => (key w x).1, fun w x => (key w x).2⟩⟩
  refine ⟨_, isCompact_closedBall 0 C, ?_⟩
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun z => by simpa using hi.bound z

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
