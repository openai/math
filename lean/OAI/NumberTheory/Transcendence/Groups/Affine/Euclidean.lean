module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Regular
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Constructions

/-!
# The Euclidean topology on preaffine spaces

`EuclideanFrame X` says the given topology is the Euclidean one
(induced by **all** coordinates). Regular maps are continuous,
Zariski closed (open) sets are closed (open).

API additions here have suffix `_euclidean` for disambiguation from
the Zariski topology API.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups

open Topology

/-- For testing continuity via regularity. -/
@[implicit_reducible]
def continuousTest (T : Type) [TopologicalSpace T] : Preaffine T where
  coords :=
    { carrier := {f | Continuous f}
      mul_mem' := fun h k => Continuous.mul h k
      add_mem' := fun h k => Continuous.add h k
      algebraMap_mem' := fun _ => continuous_const }

class EuclideanFrame (X : Type) [Preaffine X] [TopologicalSpace X] : Prop where
  test {T : Type} [TopologicalSpace T] (f : T → X) :
    letI := continuousTest T
    Continuous f ↔ Regular f

instance : EuclideanFrame ℂ where
  test {T} _ f :=
    letI := continuousTest T
    (regular_iff (f := f)).symm

section

variable {X Y : Type} [Preaffine X] [TopologicalSpace X] [EuclideanFrame X]
variable [Preaffine Y] [TopologicalSpace Y] [EuclideanFrame Y]

instance : EuclideanFrame (X × Y) where
  test {T} _ _ :=
    letI := continuousTest T
    continuous_prodMk.trans <|
      (and_congr (EuclideanFrame.test _) (EuclideanFrame.test _)).trans
        regular_prod_iff.symm

instance {ι : Type} {Z : ι → Type} [∀ i, Preaffine (Z i)]
    [∀ i, TopologicalSpace (Z i)] [∀ i, EuclideanFrame (Z i)] :
    EuclideanFrame (∀ i, Z i) where
  test {T} _ _ :=
    letI := continuousTest T
    continuous_pi_iff.trans <|
      (forall_congr' fun _ => EuclideanFrame.test _).trans regular_pi_iff.symm

instance {m n : Type} : EuclideanFrame (Matrix m n X) :=
  inferInstanceAs (EuclideanFrame (m → n → X))

instance [Monoid X] : EuclideanFrame Xˣ where
  test {T} _ _ :=
    letI := continuousTest T
    Units.continuous_iff.trans <|
      (and_congr (EuclideanFrame.test _) (EuclideanFrame.test _)).trans
        regular_units_iff.symm

instance {p : X → Prop} : EuclideanFrame (Subtype p) where
  test {T} _ _ :=
    letI := continuousTest T
    IsInducing.subtypeVal.continuous_iff.trans <|
      (EuclideanFrame.test _).trans regular_subtype_iff.symm

lemma Regular.continuous_euclidean {f : X → Y} (hf : Regular f) :
    Continuous f :=
  (EuclideanFrame.test _).mpr
    (fun _ hg => ((EuclideanFrame.test (id : X → X)).mp continuous_id) (hf hg))

lemma euclidean_le_zariski : (inferInstance : TopologicalSpace X) ≤ zariski X :=
  le_generateFrom fun _ ⟨f,he⟩ => he ▸
    isOpen_ne_fun (regular_coord f).continuous_euclidean continuous_const

lemma ZOpen.isOpen_euclidean {s : Set X} (h : ZOpen s) : IsOpen s :=
  euclidean_le_zariski _ h

lemma ZClosed.isClosed_euclidean {s : Set X} (h : ZClosed s) : IsClosed s := by
  exact ⟨euclidean_le_zariski _ h.1⟩

end

end OAI.NumberTheory.Transcendence.Groups
