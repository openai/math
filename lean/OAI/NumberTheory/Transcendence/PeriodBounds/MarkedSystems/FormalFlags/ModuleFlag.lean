module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tensor
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open scoped PowerSeries LaurentSeries

/-- A family of submodules; see `Good` for a decreasing finite flag. -/
abbrev ModuleFlag (R : Type) [CommRing R] (n : Type) := ℤ → Submodule R (n → R)

variable {R : Type} [CommRing R] {K : Type} [Field K] {m n : Type}

structure ModuleFlag.Good (F : ModuleFlag R n) : Prop where
  anti : Antitone F
  top : ∃ i, F i = ⊤
  bot : ∃ i, F i = ⊥

def ModuleFlag.jump (i : ℤ) : ModuleFlag R n := fun j => if j ≤ i then ⊤ else ⊥

def ModuleFlag.shift (d : ℤ) (F : ModuleFlag R n) : ModuleFlag R n := fun i => F (i - d)

def ModuleFlag.plus (F : ModuleFlag R m) (G : ModuleFlag R n) : ModuleFlag R (m ⊕ n) := fun i =>
  ((F i).prod (G i)).comap (Groups.vecSumEquiv m n R).symm.toLinearMap

def ModuleFlag.tensor (F : ModuleFlag R m) (G : ModuleFlag R n) : ModuleFlag R (m × n) :=
  Groups.convSub Groups.vecTensor F G

def ModuleFlag.map [Fintype m] (M : Matrix n m R) (F : ModuleFlag R m) : ModuleFlag R n := fun i =>
  (F i).map M.mulVecLin

def ModuleFlag.comap [Fintype m] (M : Matrix n m R) (G : ModuleFlag R n) : ModuleFlag R m := fun i =>
  (G i).comap M.mulVecLin

def castL (M : Matrix n m K) : Matrix n m K⸨X⸩ := M.map (algebraMap _ _)

def latticeCoord : (n → K⟦X⟧) →ₗ[K⟦X⟧] (n → K⸨X⸩) :=
  LinearMap.piMap fun _ => Algebra.linearMap _ _

def centerCoord : (n → K⟦X⟧) →ₗ[K] (n → K) :=
  LinearMap.piMap fun _ => PowerSeries.coeff 0

def ModuleFlag.integral (F : ModuleFlag K⸨X⸩ n) : ModuleFlag K⟦X⟧ n := fun i =>
  ((F i).restrictScalars K⟦X⟧).comap latticeCoord

/-- Specialization: image of the intersection with the lattice. -/
def ModuleFlag.sp (F : ModuleFlag K⸨X⸩ n) : ModuleFlag K n := fun i =>
  ((F.integral i).restrictScalars K).map centerCoord

/-- Abstract input to the generation syntax. `Map` denotes morphisms in de Rham coordinates. -/
structure Stage (K : Type) [Field K] where
  Obj (n : Type) [DecidableEq n] [Fintype n] : Type 1
  plus {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] :
    Obj m → Obj n → Obj (m ⊕ n)
  Map {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] :
    Obj m → Obj n → Matrix n m K → Prop
  Seed {n : Type} [DecidableEq n] [Fintype n] : Obj n → ModuleFlag K⸨X⸩ n → Prop

namespace Stage

variable (C : Stage K)

inductive GenL : ∀ {m : Type} [DecidableEq m] [Fintype m], C.Obj m → ModuleFlag K⸨X⸩ m → Prop
  | seed {m : Type} [DecidableEq m] [Fintype m] {X : C.Obj m} {F} :
      C.Seed X F → GenL X F
  | plus {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : C.Obj m} {Y : C.Obj n} {F G} :
      GenL X F → GenL Y G → GenL (C.plus X Y) (F.plus G)
  | comap {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : C.Obj m} {Y : C.Obj n} {M : Matrix n m K} {G} :
      C.Map X Y M → Function.Injective M.mulVec → GenL Y G → GenL X (G.comap (castL M))
  | map {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : C.Obj m} {Y : C.Obj n} {M : Matrix n m K} {F} :
      C.Map X Y M → Function.Surjective M.mulVec → GenL X F → GenL Y (F.map (castL M))

inductive GenK : ∀ {m : Type} [DecidableEq m] [Fintype m], C.Obj m → ModuleFlag K m → Prop
  | sp {m : Type} [DecidableEq m] [Fintype m] {X : C.Obj m} {F} :
      C.GenL X F → GenK X F.sp
  | plus {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : C.Obj m} {Y : C.Obj n} {F G} :
      GenK X F → GenK Y G → GenK (C.plus X Y) (F.plus G)
  | comap {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : C.Obj m} {Y : C.Obj n} {M : Matrix n m K} {G} :
      C.Map X Y M → Function.Injective M.mulVec → GenK Y G → GenK X (G.comap M)
  | map {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : C.Obj m} {Y : C.Obj n} {M : Matrix n m K} {F} :
      C.Map X Y M → Function.Surjective M.mulVec → GenK X F → GenK Y (F.map M)

end Stage

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
