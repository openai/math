module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Ripple
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.CategoryTheory.Langlands.WindowTensor

/-!
# Two concessions at a valid station

Price at an open legend doesn't change upon reframing a pose.
And the earnings test at that price permits one-sided pose anchors.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ingress

open CategoryTheory.Langlands
open Emolument PressureRoots Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

def Still (π : Legend.Patch l) : Prop :=
  ∀ {I : Type} {U : UFrame I} {y} {r : Station I l y} {A}, r.Valid U A →
    ∀ {Z σ} {L : Legend l y Z σ}, Z = A.slots → π.ok L r.v0 →
    ∀ {b}, b ∈ L.O.costs → ∀ᶠ i in U.f, ∀ x x' : r.poses A i,
      Reframe x x' → b (L.loc x) = b (L.loc x')

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

structure Border (π : Legend.Patch l) (H : Fleet R p) : Prop where
  still : Still π
  ripple {I : Type} {U : UFrame I} [U.CI] {y} {T : I → Terrain l y} {t z A}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]
    [StarTensor C] [WindowTensor C] {D : Vox R p C} :
    H.has D → (Terrain.land T t z).Valid U A →
    ∀ {Z σ} {L : Legend l y Z σ}, Z = A.slots → π.OpenAt L t.venue →
    ∀ {b}, L.O.Valid b →
    Ripple U D T (H.gears S.chassis) (fun i => A.withZoom (z i))
      (Z := A.slots) (fun _ x => b (L.loc x))

end OAI.NumberTheory.Langlands.LatticeModifications.Ingress
