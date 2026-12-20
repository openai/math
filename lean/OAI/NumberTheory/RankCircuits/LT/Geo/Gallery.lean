module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Ribbon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {ι : Type} [Fintype ι] {L H P : ι → Type}
    [∀ j, CommGroup (L j)] [∀ j, TopologicalSpace (L j)]
    [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
    {i : ∀ j, L j →* H j}

def Eye.pi (e : ∀ j, Eye (i j)) : Eye (MonoidHom.piMap i) where
  dom := {x | ∀ j, x j ∈ (e j).dom}
  q x j := (e j).q (x j)
  op := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => (e j).op.preimage (continuous_apply j)
  cont := continuousOn_pi.mpr fun j =>
    (e j).cont.comp (continuous_apply j).continuousOn fun _ h => h j
  stable _ _ h j := (e j).stable _ _ (h j)
  q_mul _ _ h := funext fun j => (e j).q_mul _ _ (h j)

variable [∀ j, TopologicalSpace (P j)] [∀ j, IsTopologicalGroup (H j)]
    [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
    [∀ j, LocallyCompactSpace (H j)] [∀ j, SecondCountableTopology (H j)]
    {χ : ∀ j, H j → P j} {orbit : ∀ j, H j → H j} {r : ∀ j, L j → P j}
    {μ : ∀ j, Measure (H j)} [∀ j, (μ j).IsHaarMeasure] {c : ι → ℝ}

theorem Ribbon.pi (m : Measure (∀ j, H j)) [m.IsHaarMeasure]
    (a : ∀ j, Ribbon (μ j) (χ j) (orbit j) (i j) (r j) (c j)) :
    Ribbon m (Pi.map χ) (Pi.map orbit) (MonoidHom.piMap i) (Pi.map r) (∏ j, c j) where
  cast_cont := continuous_pi fun j => (a j).cast_cont.comp (continuous_apply j)
  orb_cont := continuous_pi fun j => (a j).orb_cont.comp (continuous_apply j)
  inc_cont := continuous_pi fun j => (a j).inc_cont.comp (continuous_apply j)
  rad_cont := continuous_pi fun j => (a j).rad_cont.comp (continuous_apply j)
  cast y := by
    constructor
    · intro h
      choose g hg using fun j => ((a j).cast (y j)).mp (congrFun h j)
      exact ⟨g, funext hg⟩
    · rintro ⟨g,rfl⟩
      exact funext fun j => (a j).on_orbit (g j)
  stabilizer x y := by
    constructor
    · intro h
      choose t ht using fun j => ((a j).stabilizer (x j) (y j)).mp (congrFun h j)
      exact ⟨t, funext ht⟩
    · rintro ⟨t,rfl⟩
      exact funext fun j => ((a j).act (t j) (x j)).symm
  charts g := by
    choose e F hd hq he hf using fun j => (a j).charts (g j)
    refine ⟨Eye.pi e,Pi.map F,hd,funext hq,
      (fun x h => funext fun j => he j _ (h j)), fun x h one => ?_⟩
    have l j := hf j _ (h j) (congrFun one j)
    refine ⟨funext (fun j => (l j).1), ?_⟩
    rw [Measure.isMulLeftInvariant_eq_smul m (Measure.pi μ)]
    exact (Pulse.pi fun j => (l j).2).smul ↑(m.haarScalarFactor (Measure.pi μ))

end OAI.NumberTheory.RankCircuits.LT.Geo
