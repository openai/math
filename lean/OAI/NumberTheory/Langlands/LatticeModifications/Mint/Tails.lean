module

public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.Price.IntegralRead
public import OAI.NumberTheory.Langlands.Cuts.Coh
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.EquivBasic
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Full mints

One zeroth cohomology choice throughout.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mint

open scoped Ac

variable {H K : Heart} (Y : Mint K)

abbrev withView (f : AF H.C K.C) : Mint H := ⟨Y.metal, f.seq Y.lift⟩

variable {Y}

lemma Good.withView {f : AF H.C K.C} (h : Y.Good 1) (k : f.Scales 1) :
    (Y.withView f).Good 1 :=
  ⟨h.metal,k.exact.seq h.exact,one_pos,fun X => (h.mass _).trans
    (congrArg _ (k.len_eq X))⟩

variable (Y)

structure Tails : Prop extends Y.Good 1 where
  equiv : Y.lift.IsEquiv

open Classical in
def pay : AF Y.metal.heart K.C :=
  if h : Y.lift.IsEquiv then h.equiv.inverse else
  { obj := fun _ => 0
    map := fun _ => 0
    map_aid := fun _ => (Mor.aid_zero _).symm
    map_seq := by intros; simp
    map_add := fun _ _ => (zero_add _).symm }

abbrev rise : AF K.C Y.metal.C.triCat.ac :=
  Y.lift.seq (Y.metal.price.heartIncl (-1/2))

@[instance_reducible]
def H0 : AF Y.metal.C.triCat.ac K.C :=
  (Y.metal.price.coh (-1/2)).seq Y.pay

namespace Tails
variable {Y} (y : Y.Tails)
include y

theorem paid : Y.pay = y.equiv.equiv.inverse :=
  dite_eq_left _

theorem isEquiv : Y.pay.IsEquiv := y.paid ▸ y.equiv.equiv.symm.isEquiv

def bal : AI (AF.id _) (Y.lift.seq Y.pay) := by
  rw [y.paid]
  exact y.equiv.equiv.unit

def retract : AI ((Y.metal.price.heartIncl (-1/2)).seq Y.H0) Y.pay :=
  ((Y.metal.price.heartCoh (-1/2)).post Y.pay).symm

def settle : AI (Y.rise.seq Y.H0) (AF.id K.C) :=
  ((retract (Y := Y)).pre Y.lift).trans y.bal.symm

theorem len (X) : len _ (Y.pay X) = Y.metal.price.mass X.1 := by
  let h := y.metal.integral
  let := h.iMeasured
  obtain ⟨A,⟨e⟩⟩ := y.equiv.essSurj X
  rw [← h.iMeasured_length, ← (Langlands.len _).iso e,
    ← (Langlands.len _).iso (Y.pay.iso e),
    h.iMeasured_length, y.mass, one_mul]
  exact ((Langlands.len _).iso (y.bal.app A)).symm

lemma zeroth : Y.metal.price.Zeroth Y.H0 := by
  let h := y.metal.integral
  let := h.iMeasured
  have k := h.iMeasured_zeroth
  refine ⟨h, fun t => y.isEquiv.exact.map_exact (k.exact t), fun X => (y.len _).trans ?_⟩
  rw [← h.iMeasured_length]
  exact k.length X

end Tails
end OAI.NumberTheory.Langlands.LatticeModifications.Mint

