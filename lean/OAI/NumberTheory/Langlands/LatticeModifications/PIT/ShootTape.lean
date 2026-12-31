module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-! # Shoots as Tape -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {a b : Grain M.N}

def Shoot.tape (f : Shoot M a b) : Tape M a.box b.box := fun i _ _ => f.val i

def Tape.shoot (f : Tape M a.box b.box) : Shoot M a b := fun i => (f.val i).at () ()

@[simp] theorem Shoot.tape_mx (f : Shoot M a b) : f.tape.mx = f.mx := rfl

@[simp] theorem Shoot.tape_shoot (f : Shoot M a b) : f.tape.shoot = f := rfl

@[simp] theorem Tape.shoot_tape (f : Tape M a.box b.box) : f.shoot.tape = f := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
