module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Ensemble.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.LiveRide
import OAI.NumberTheory.Langlands.EquivBasic

/-! # Reflecting rides from the air -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open PIT _root_.CategoryTheory

variable {G : DG.Graph} {T : Type} [Category* T]
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {C D : Ac.{0}}

def hear (V : Roll G T C) (f : AF C D) : Staff G T D where
  obj x p := f (V.obj x p)
  map x {_ _} g := f.map (V.map x g)
  stroke e p := f.map (V.stroke e p)

namespace Plays

variable [Serre.Available.{0}] {I : Type} {p : I → Film} {U : UFrame I}


variable {w : Ensemble p N} {V : Roll G T C} {r : G.Carriage N} {f : AF C (amber U p).C}
  (z : Plays (hear V (f.seq (light U p))) V.live r (w.radio U))

local notation "inc" => light_sat U p

set_option backward.isDefEq.respectTransparency.types false in
include z in
theorem descend :
    Nonempty (V.LiveRide r f (w.short.stage U)) := by
  have hf := (inc).faithful
  refine ⟨{
    go := fun x a q h i => (inc).full.preimageIso hf (z.go x a q h i)
    ray := ?_, edge := ?_, push := ?_, unit := ?_, assoc := ?_
  }⟩
  · intros
    apply hf
    rw [AF.map_seq, AF.map_seq, Ensemble.light_key,
        AF.Full.map_preimageIso_hom, AF.Full.map_preimageIso_hom]
    exact z.ray ..

  · intros
    apply hf
    rw [AF.map_seq, AF.map_seq, Ensemble.light_key,
        AF.Full.map_preimageIso_hom, AF.Full.map_preimageIso_hom]
    exact z.edge ..
  · intros
    apply hf
    rw [AF.map_seq, AF.map_seq, Ensemble.light_tune,
        AF.Full.map_preimageIso_hom, AF.Full.map_preimageIso_hom]
    exact z.push ..
  · intro x
    obtain ⟨e,h⟩ := z.unit x
    refine ⟨e, fun _ _ _ => hf ?_⟩
    rw [AF.map_seq, AF.Full.map_preimageIso_hom, Ensemble.light_unit]
    exact h ..
  · intro x a b
    obtain ⟨e,h⟩ := z.assoc x a b
    refine ⟨e, fun _ _ _ _ _ => hf ?_⟩
    rw [AF.map_seq, AF.map_seq, AF.map_seq, Ensemble.light_key, Ensemble.light_join,
        AF.Full.map_preimageIso_hom, AF.Full.map_preimageIso_hom, AF.Full.map_preimageIso_hom]
    exact h ..

end Plays
end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
