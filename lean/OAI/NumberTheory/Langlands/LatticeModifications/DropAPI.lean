module

public import OAI.NumberTheory.Langlands.LatticeModifications.Witness.Witness
public import OAI.NumberTheory.Langlands.ResidueBundle
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import Mathlib.Topology.NoetherianSpace

/-! # Descent for a contracted Demazure family -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p]

/-- Lattices contained in standard, of colength `d`. -/
structure lat.Box {X : Space k} (d : ℕ) (L : X ⟶ lat p k n) : Prop where
  below {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    lat.lattice (L.app x) ≤ Lat.std ..
  above {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    shrinkBy (d:ℤ) (Lat.std ..) ≤ lat.lattice (L.app x)
  colength (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (x : X (CommAlgCat.of k K)) :
    (lat.lattice (L.app x)).mass = -(d:ℤ)

variable (p k)

class DropAPI [IsAlgClosed k] : Prop where
  desc {n d : ℕ} {X Y : Space k}
      [IsScheme X] [IsScheme Y] [PerfectLocal p X] [PerfectLocal p Y]
      [NoetherianSpace X.Pt]
      (f : Y ⟶ X)
      (hs : Function.Surjective (ptMap f))
      (hf : UniversallyClosed f)
      (hk : ∀ x : X.Pt, ∃ y : Y (CommAlgCat.of k k), x ⤳ point (f.app y) ⊥)
      {L : Y ⟶ lat p k n}
      (box : lat.Box d L)
      (w : pb.fst f f ≫ L = pb.snd f f ≫ L) :
    ∃ M, lat.Box d M ∧ f ≫ M = L

end OAI.NumberTheory.Langlands.LatticeModifications
