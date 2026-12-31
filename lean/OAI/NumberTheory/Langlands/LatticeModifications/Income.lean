module

public import OAI.NumberTheory.Langlands.LatticeModifications.Prize
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-!
# Payments in actual terrains

Ordinary arithmetic stations need the full income on **single-slot**
words; elsewhere here record just the sharp efficiency of ordinary poses.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Terrain Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]

structure Terrain.Lunch {I : Type} (o : Outpost B)
    {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
    (T : I → Terrain l y) (t : Terrain l y) (U : UFrame I)
    (z : I → Badge → ℕ) (A : Badges) : Prop where
  valid : (cap o T t z A).Valid U
  efficient : (cap o T t z A).Efficient U
  paid : A.slots.card = 1 → Paid o T t U z A

def Outpost.Income (o : Outpost B) (l : S.Scope o.p) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
    {f : Face} {T : I → Terrain l y} {t : Terrain l y} {A z},
  Terrain.Climate U f T t → Terrain.Fits f t → Terrain.On U f A z →
    A.Nonempty → Terrain.Lunch o T t U z A

end OAI.NumberTheory.Langlands.LatticeModifications
