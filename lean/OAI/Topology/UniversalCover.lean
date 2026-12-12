module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-!
# Universal covers of locally contractible spaces

For a connected, strongly locally contractible space, the action on homotopy
classes of paths from a chosen base point gives a simply connected covering.
-/

public section

namespace OAI.Topology

structure UniversalCover {X : Type} [TopologicalSpace X] (x : X) where
  Cover : Type
  [top : TopologicalSpace Cover]
  [simply : SimplyConnectedSpace Cover]
  proj : C(Cover, X)
  covering : IsCoveringMap proj
  surjective : Function.Surjective proj
  origin : Cover
  proj_origin : proj origin = x

attribute [instance] UniversalCover.top UniversalCover.simply

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves in
open Path.Homotopic.Quotient in
theorem exists_universalCover {X : Type} [TopologicalSpace X]
    [StronglyLocallyContractibleSpace X] [ConnectedSpace X] (x : X) :
    Nonempty (UniversalCover x) := by
  have : PathConnectedSpace X := .of_locallyPathConnectedSpace
  let T : PathAction (πpath x) := {
    act := fun q => ⟨(·.trans q), (·.trans q.symm),
      fun _ => by simp [trans_assoc], fun _ => by simp [trans_assoc]⟩
    act_trans := fun _ _ _ => (trans_assoc ..).symm }
  obtain ⟨E, top, p, hp, ⟨e⟩⟩ := T.exists_covering
  let P : C(E, X) := ⟨p, hp.continuous⟩
  have ps (y : X) : ∃ a, p a = y :=
    ⟨_, (e.e y (.mk <| PathConnectedSpace.somePath x y)).property⟩
  let w (a : E) : πpath x (p a) := (e.e _).symm ⟨a, rfl⟩
  have path (a b : E) (q : πpath (p a) (p b)) :
      (∃ Q : πpath a b, Q.map P = q) ↔ q = (w a).symm.trans (w b) := by
    calc
      _ ↔ hp.monodromy q ⟨a, rfl⟩ = ⟨b, rfl⟩ := by rw [Covering.monodromy_eq_iff]; simp [P]
      _ ↔ (w a).trans q = w b := by
        rw [← (e.e _).injective.eq_iff]
        change _ ↔ e.e _ (T.act q (w a)) = _
        rw [← e.commutes]; simp [w]
      _ ↔ _ := by
        constructor
        · intro h; rw [← h]; simp [← trans_assoc]
        · rintro rfl; simp [← trans_assoc]
  obtain ⟨a, ha⟩ := ps x
  have : SimplyConnectedSpace E := by
    refine simply_connected_iff_paths_homotopic.mpr ⟨⟨⟨a⟩, ?_⟩, fun b c => ⟨fun q r => ?_⟩⟩
    · intro b c
      obtain ⟨q, _⟩ := (path b c _).mpr rfl
      exact ⟨Quotient.out q⟩
    · exact hp.injective_path_homotopic_map b c
        (((path b c _).mp ⟨q, rfl⟩).trans ((path b c _).mp ⟨r, rfl⟩).symm)
  exact ⟨⟨E, P, hp, ps, a, ha⟩⟩

end OAI.Topology
