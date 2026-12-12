module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.IsMixedTate

/-! # Mumford–Tate equality on mixed Tate systems

Statement for Paper 2 cor:hodgetate on systems. As with the other
statements, see also the identification results: `IsMixedTate` systems,
with `RSys` morphisms, groups and torsors, model the actual motivic category,
with morphisms, groups and torsors.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups Matrix

structure MTHodgeTheorem : Prop where
  mhs {n : Type} [DecidableEq n] [Fintype n] {X : HSys n} :
    IsMixedTate X → X.IsMHS id
  mt {n : Type} [DecidableEq n] [Fintype n] {X : HSys n} {M : MHS n} :
    IsMixedTate X → X.HasMHS id M → M.mt = X.group
  fully_faithful {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : HSys n} {Y : HSys m} {M : MHS n} {N : MHS m} :
    IsMixedTate X → IsMixedTate Y → X.HasMHS id M → Y.HasMHS id N →
      ∀ f, X.IsHom Y f ↔ M.IsHom N f
  tensors {n : Type} [DecidableEq n] [Fintype n] {X : HSys n} {M : MHS n} :
    IsMixedTate X → X.HasMHS id M →
      ∀ v, M.IsHodge v → (RSys.unit qbar HT).IsHom X (replicateCol Unit v)

end OAI.NumberTheory.Transcendence.MixedTate
