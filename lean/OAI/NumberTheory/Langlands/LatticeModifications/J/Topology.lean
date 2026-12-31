module

import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import OAI.NumberTheory.Langlands.LatticeModifications.JBasic
public import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix

/-! # Topology on rational gauges -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}

namespace J

open scoped Laurent.PAdic
open Topology

instance : TopologicalSpace (J p k n σ) :=
  inferInstanceAs (TopologicalSpace (subgroup p k n σ))

instance : IsTopologicalGroup (J p k n σ) :=
  inferInstanceAs (IsTopologicalGroup (subgroup p k n σ))

instance : T2Space (J p k n σ) :=
  inferInstanceAs (T2Space (subgroup p k n σ))

lemma embedding_gauge : IsEmbedding (gauge (p := p) (k := k) (n := n) (σ := σ)) :=
  IsEmbedding.subtypeVal

lemma continuous_gauge : Continuous (gauge (p := p) (k := k) (n := n) (σ := σ)) :=
  embedding_gauge.continuous

lemma continuous_entry (e : E) (i j : Fin n) :
    Continuous (fun x : J p k n σ => (gauge x e).val i j) :=
  (Units.continuous_val.comp ((continuous_apply e).comp continuous_gauge)).matrix_elem i j

instance : TotallyDisconnectedSpace (J p k n σ) := by
  constructor
  intro s _ hs x hx y hy
  refine ext (funext fun e => Units.ext (Matrix.ext fun i j => ?_))
  exact (hs.image _ (continuous_entry e i j).continuousOn).subsingleton
    (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)

end J
end OAI.NumberTheory.Langlands.LatticeModifications
