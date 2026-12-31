module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage.ThreadReel
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Screen

/-!
# Footage samples
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Lab

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {x : Lot K I} {y : Lot K J}
variable {L : Type} {W : UFrame L} {A B : L → Type} {π : ∀ i, A i → I} {ρ : ∀ i, B i → J}
variable {u : Lot.Footage x W π} {v : Lot.Footage y W ρ}

variable {ι : Type} {M : Lab ι} {m : Seal.Mode}
variable {X : Screen x e M} {Y : Screen y e M}
variable {R : ∀ i, Screen (u.row i) e M} {S : ∀ i, Screen (v.row i) e M}

abbrev listing (u : x.Footage W π) (m : Seal.Mode) (R : ∀ i, Screen (u.row i) e M) :=
  Catalog.family W (fun i => (R i).sec m)

abbrev Shows (u : x.Footage W π) (m : Seal.Mode) (X : Screen x e M)
    (R : ∀ i, Screen (u.row i) e M) :=
  u.clips.Emulates (X.sec m) (u.listing m R) (X.gen m) (fun i => (R i).gen m)

lemma Shows.prints {f} (a : u.Shows m X R f) :
    (u.listing m R).bup.Issues
      (fun i => ((u.clips.lift e i).fill ((R i).gen m)).pre (u.toClip e))
      (((X.key m).pre (u.toCore e)).post f.h) := by
  have q := Catalog.Echoes.issues a |>.pre (u.toClip e)
  change (u.listing m R).bup.Issues _
    (((X.gen m).pre ((u.toCore e).comp (x.take e))).post f.h)
  rw [core, ← u.clip]
  exact q

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage
