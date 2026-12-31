module

public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.TesterFuse
public import OAI.NumberTheory.Langlands.BiproConcrete
public import OAI.NumberTheory.Langlands.PiAbel

/-!
# Finite family of exact functors, mixed by biproduct
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {I : Type} {D : Ac.{0}} [Abel D]

structure Mixer (C : I → Ac.{0}) [∀ i, Abel (C i)] (D : Ac.{0}) [Abel D] where
  lane : ∀ i, AF (C i) D
  exact : ∀ i, (lane i).Exact

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] {X Y : ∀ i, C i}

namespace Mixer

@[instance_reducible]
def id (I : Type) (D : Ac.{0}) [Abel D] : Mixer (fun _ : I => D) D where
  lane _ := AF.id D
  exact _ := by intro _ _ _ _ _ h; exact h

variable [Fintype I] (w : Mixer C D)

@[instance_reducible]
def fuse : Fuse C D where
  af :=
    { obj := fun X => bipro fun i => w.lane i (X i)
      map := fun f => bipro.map fun i => (w.lane i).map (f.coord i)
      map_aid := by intro; simp
      map_add := by intros; simp [bipro.map_add]
      map_seq := by intros; simp [bipro.map_seq_map] }
  exact := by
    rw [AF.exact_iff]
    intro X Y Z f g h
    exact (bipro.exact_map_iff ..).mpr fun i =>
      (w.exact i).map_exact ((ExactA.pi_iff ..).mp h i)

theorem map (f : ∀ i, Mor (X i) (Y i)) :
    w.fuse.map f = bipro.map fun i => (w.lane i).map (f i) := rfl

theorem cut (U : ∀ i, Sb (X i)) :
    w.fuse.cut U = Sb.prodPi fun i => (w.lane i).sub (U i) := by
  erw [Fuse.cut, Fuse.pack, w.fuse.exact.sub_range]
  change (bipro.map fun i => (w.lane i).map (U i).incl).range = _
  rw [bipro.range_map]
  rfl

end Mixer

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
