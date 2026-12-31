module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight
public import OAI.NumberTheory.Langlands.Probe.SubLine.Discrete
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-! # Prism detection -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open Probe DG _root_.CategoryTheory Filter

-- Control projection reductions across DG evaluation wrappers.
set_option backward.isDefEq.lazyProjDelta false in
theorem gleam [SubLine.PatchAPI.{0}] : PrismLaw where
  clean {σ} _ d {M} _ := by
    refine ⟨fun e h => Metal.ok.iso h e, ?_, ?_⟩
    · intro X Y x y f g h
      obtain ⟨a,t⟩ := eventually_atTop.mp
        (eventually_map.mp ((x.and y).and h))
      apply (SubLine.Patch.tail a .rfl).ext _ (fun i hi => (t i hi).2)
      exact fun i hi j hj => Metal.ok.noNeg (t i hi).1.1 (t j hj).1.2
    · intro p hp X Y x y f h
      obtain ⟨a,t⟩ := eventually_atTop.mp (eventually_map.mp hp)
      let s := {i | p (bundle d i)}
      have k : SubLine.Clean s X Y :=
        fun i hi j hj => Metal.ok.noNeg (x _ hi) (y _ hj)
      have w : SubLine.Patch s := .tail a fun i hi => t i hi
      obtain ⟨g,b⟩ := w.exists_lift k (fun i hi => f _ hi) (fun _ _ _ _ _ => h _ _ _)
      exact ⟨g,fun i hi => b i.level hi⟩

end OAI.NumberTheory.Langlands.LatticeModifications
