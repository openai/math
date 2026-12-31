module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Input
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RepPrisms

/-!
# The bridge: W in frame coordinates

The split basis at the donor really is defined and integral in the frame.
A rational change of marking is the given local change after switching bases.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix MGL

variable {F : Type} [Field F] [NumberField F]

namespace FieldSetup.Scope

variable {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p)

structure Bridge : Prop where
  compatible : ∃ f, l.Compatible f
  int (d) : Fr.IntM d l.Bf.val
  intInv (d) : Fr.IntM d (l.Bf⁻¹).val
  twist_self {k : ℤ} (h : l.perm ^ k = 1) :
    Coil.twist p k l.Bf = l.Bf
  twist_combine (k x y) :
    Coil.twist p k (l.combine (x, y)) = l.combine
      ((fun i => Coil.twist p k (x ((l.perm ^ k).symm i))),
       (fun i => Coil.twist p k (y ((l.perm ^ k).symm i))))
  combine_gauge (j) :
    l.combine (l.field.gauge j, l.field.gauge j) =
      Fr.rat (S.Wp p (insertPrime (l.localize j)))
  logDet_gauge (j) :
    (logDet (insertPrime (l.localize j))).toAdd =
      -(Digit.logP p) * vertexDeg (S := S) (l.field.gauge j)

end FieldSetup.Scope

class HaveBridge : Prop where
  law {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) : l.Bridge

lemma FieldSetup.Scope.bridge [HaveBridge] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) : l.Bridge := HaveBridge.law l

end OAI.NumberTheory.Langlands.LatticeModifications
