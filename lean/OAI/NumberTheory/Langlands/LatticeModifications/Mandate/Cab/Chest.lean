module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Pod
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Observer
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Reins

/-!
# Unary chest

Funding and honor promises of a cab at a common geometry head.
There are no choices in this promise; it applies simultaneously
to both slots, all track summits, rigs, width markers and jobs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Supply Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

open PIT Peak
namespace Cab

variable {P : Site l y} {M : Machine I}

structure Chest (r : Cab M P) (H : Head P) : Prop where
  opened (d X) : (r.till H d X).Opened
  posted (d X) : (r.till H d X).deposit.Posted
  daybreak (d) : ∃ k, Daybreak r.U r.kit (P.side d) k
  adjusted (d) : (r.station (P.side d)).Adjusted
  window (d X) {j : Job M} : j.Valid r.U →
    (r.till H d X).deposit.Window (j.wharf (r.station (P.side d)))
  fullBond (d X) {j : Job M} (h) : j.Valid r.U →
    (r.pod H d X j h).P.FullBond (r.pod H d X j h).edict (r.pod H d X j h).P.bill
  rich (d X) {j : Job M} (h) : j.Valid r.U →
    (r.pod H d X j h).edict.program.test.Rich S.clock.totalDim
  reins (d X j h) (i : Job M) (turret mount)
      (T : Track H) {Ω : Worth.Mask S} (σ : Summit T.path Ω) :
    let Q := r.floor (σ.eagle H.k)
    Q.Bonus →
    Q.Reins (v := ⟨i.wharf r.wheel, turret, r.paid.mask, mount⟩)
      (H.price d X) d (r.caller H d X j h)

variable {r : Cab M P} {H : Head P}

lemma calls (r : Cab M P) (H : Head P) (d X j h) :
    (r.caller H d X j h).Calls r.paid.mask :=
  (r.till H d X).deposit.calls (j.wharf (r.station (P.side d))) h

lemma Chest.noon (c : r.Chest H) (d X j h) : (r.caller H d X j h).Noon :=
  (r.till H d X).deposit.noon (j.wharf (r.station (P.side d))) h (c.posted d X)

lemma Chest.basic (c : r.Chest H) (d X) {j : Job M} (h) (hj : j.Valid r.U) :
    (r.pod H d X j h).edict.Basic :=
  (c.fullBond d X h hj).basic

end Cab
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
