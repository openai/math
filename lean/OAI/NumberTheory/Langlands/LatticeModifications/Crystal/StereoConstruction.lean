module

public import OAI.NumberTheory.Langlands.BT.WorldAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Stereo
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Flat visibility from BT-calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal


open Set MeasureTheory

universe u v

theorem stereoAPI [BT.WorldAPI.{u,v}] [BT.AptAPI.{v}] : StereoAPI.{u,v} := by
  classical
  constructor
  intro ι _ X _ _ _ _ F h
  let := BT.metricSpace X
  let : MeasurableSpace (StrongDual ℝ (ι → ℝ)) := borel _
  let : BorelSpace (StrongDual ℝ (ι → ℝ)) := ⟨rfl⟩
  have aff (x y : ι → ℝ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      F ((1 - t) • x + t • y) = interp (F x) (F y) t := by
    refine eq_of_le_of_rk_ge ((BT.isGLB_interp _ _ ht ht').2 ?_) ?_
    · rintro _ ⟨s, rfl⟩
      exact h.chord x y ht ht' s
    · rw [BT.rk_interp _ _ ht ht', h.rank _ _ ht ht']
  obtain ⟨W⟩ := BT.flat_world F aff h.bounded
  let := W.finite
  let p (l : StrongDual ℝ (ι → ℝ)) (i : ι) := -l (Pi.single i 1)
  have Cp : Continuous p := continuous_pi fun _ => (continuous_id.clm_apply continuous_const).neg
  have e (l) (u : ι → ℝ) : -(u ⬝ᵥ p l) = l u := by
    have hu : ∑ i, u i • (Pi.single i 1 : ι → ℝ) = u := by ext; simp [Pi.single_apply]
    simpa [p, dotProduct, ← Finset.sum_neg_distrib] using congrArg l hu
  refine ⟨{
    μ := W.μ.map p
    finite := inferInstance
    compact := by
      obtain ⟨K, hK, g⟩ := W.compact
      refine ⟨p '' K, hK.image Cp, (ae_map_iff Cp.measurable.aemeasurable
        (hK.image Cp).measurableSet).mpr ?_⟩
      exact g.mono fun x hx => mem_image_of_mem _ hx
    core := fun f a => Continuous f ∧ W.Rel (fun l => f (p l)) a
    plane := fun u => ⟨by unfold dotProduct; fun_prop, by
      simp only [e]
      exact W.linear _⟩
    roll := fun hf s => ⟨hf.1.add continuous_const, W.roll hf.2 s⟩
    sup := fun hf hg => ⟨hf.1.max hg.1, W.sup hf.2 hg.2⟩
    inf := fun hf hg => ⟨hf.1.min hg.1, W.inf hf.2 hg.2⟩
    continuous := fun hf => hf.1
    rk_eq := fun hf => by
      rw [W.rk_eq hf.2,
        integral_map Cp.measurable.aemeasurable hf.1.aestronglyMeasurable]
  }⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Crystal
