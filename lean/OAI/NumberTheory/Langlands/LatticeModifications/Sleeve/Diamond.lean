module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
# Through a square of vault payments
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open LongBridge
variable {I : Type} {M : Machine I} {p : Lamps M} {U : UFrame I} [Serre.Available.{0}]
    {a b c d : Batch M.N}


abbrev Ready (U : UFrame I) (q : Vault p) (a : Batch M.N) := Ports.Good U (q.ports a)

variable {A B C D : Vault p}

lemma square (x : Ready U A a) (y : Ready U B b)
    {f : Tape M a b} (h : A.Earns B U f) :
    x.sq.Square y.sq (wireMap U p f) ((light U _).map (A.map B U f)) :=
  x.square y _ (h false) (h true)

variable {f : Tape M a b} {g : Tape M b d} {f' : Tape M a c} {g' : Tape M c d}

lemma diamond_wire (p : Lamps M)
    (h : ∀ᶠ i in U.f, (f.val i).seq (g.val i) = (f'.val i).seq (g'.val i)) :
    wireMap U p f ≫ₐ wireMap U p g = wireMap U p f' ≫ₐ wireMap U p g' := by
  unfold wireMap
  rw [← (wheel U p).fuse.map_seq, ← (wheel U p).fuse.map_seq]
  apply Fog.map_congr
  refine h.mono fun i eq => ?_
  unfold Tape.map
  erw [← (p i).eye.map_seq, ← (p i).eye.map_seq, ← Machine.fire_seq, ← Machine.fire_seq, eq]

lemma diamond
    (x : Ready U A a) (y : Ready U B b) (z : Ready U C c) (w : Ready U D d)
    (i : A.Earns B U f) (j : B.Earns D U g) (i' : A.Earns C U f') (j' : C.Earns D U g')
    (h : ∀ᶠ i in U.f, (f.val i).seq (g.val i) = (f'.val i).seq (g'.val i)) :
    A.map B U f ≫ₐ B.map D U g = A.map C U f' ≫ₐ C.map D U g' := by
  apply (light_sat U _).faithful
  rw [AF.map_seq, AF.map_seq]
  apply ((square x y i).seq (square y w j)).unique
  erw [diamond_wire p h]
  exact (square x z i').seq (square z w j')
