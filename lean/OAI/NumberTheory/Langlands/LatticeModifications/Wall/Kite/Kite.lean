module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Olive
public import OAI.NumberTheory.Langlands.AG.Wing.Clean
public import OAI.NumberTheory.Langlands.AG.Wing.Fire.Ramp
public import OAI.NumberTheory.Langlands.AG.Actor

/-! # Inputs for a two-wing model -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG
open AG.Wing

variable {R : Roster} {W : Shape R} {T : Trait W} {ι : Type}
variable {l m : ℕ} {n : ℕ+}

structure Kite (W : Shape R) (ι : Type) (l : ℕ) where
  base : Stem (W.table l) ι
  F : Fire R.p base (Layer.plain W l).space

namespace Kite

abbrev air (T : Trait W) (l : ℕ) := ((Layer.plain W l).reframe T).gd

structure Good (K : Kite W ι l) (T : Trait W) (n : ℕ+) : Prop where
  level : 0 < l
  clip : K.F.δ = W.clip l n
  flam : K.F.sp = W.flam l
  clean : K.base.Clean (Nat.card (W.Full l))
  keeps : (W.dance l).gd.KeepsIdeal K.base.ideal
  surcharge : (air T l).Surcharge K.F.w.ideal
  ramp : K.F.Ramp (air T l)

def totalDrop (W : Shape R) (h : l ≤ m) :
    (Layer.plain W m).space ⟶ (Layer.plain W l).space :=
  Space.prod.map (𝟙 R.line) (W.forget (by exact_mod_cast h))

def Above (K' : Kite W ι m) (K : Kite W ι l) (h : l ≤ m) : Prop :=
  ∀ i, (K.F.w.x i).pull (totalDrop W h) = K'.F.w.x i


structure Strong (K : Kite W ι l) (T : Trait W) (n : ℕ+) : Prop extends K.Good T n where
  lift : ∀ {j : ℕ} (h : l ≤ j), ∃ L : Kite W ι j, L.Good T n ∧ L.Above K h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
