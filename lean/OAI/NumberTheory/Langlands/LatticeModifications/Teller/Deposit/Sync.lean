module

public import OAI.NumberTheory.Langlands.LatticeModifications.Deposit
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Reel.Reflects.Reflect
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TellerRetake

/-!
# Synchronizing on a ray

We're passing from one station to another. The machines are identical
up to revision (books), and even the lamps agree. We need:

1. annual plate comparison on plain words;
2. backing by common step coupons from the old station.

Here are per-ray criteria; no span or leg language needed yet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply

variable {I : Type} {M : Machine I} {R : M.Revision}

namespace Teller.Deposit

open Wall Teller

variable {X Y : Roster} {S : Wall.Shape X} {T : Wall.Shape Y}
    {s t : Station I} {v : Viewer M} {P : Counter S s.F} {Q : Counter T t.F}

structure Sync (a : Deposit s v P) (b : Deposit t (v.revise R) Q)
    (x : Qty) (c : P.Yaw) (d : Q.Yaw) : Prop where
  plate (k) : (a.office.duo.cut c k).Alike (R := R) (b.office.duo.cut d k) s x
  program : ∃ r r', Reel.Reflects (R := R) r r' s x c d ∧
    r.Reliable a.award s x c ∧ r'.Reliable b.award t x d ∧ r.Knits s x c

end Teller.Deposit
end OAI.NumberTheory.Langlands.LatticeModifications
