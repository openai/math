module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Ambi
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
import OAI.NumberTheory.Langlands.LatticeModifications.Census.Shines.SeatPlate
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bounce

/-!
# Payment upon ingress

The station transfer via Ambi applies to any patch fee:
choose crown for the legend and model for the fee.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ingress
open Campaign PressureRoots

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {c : Census}

universe u

public theorem gate (rad : c.Shines) (ambi : c.Ambi) (l : S.Scope p) :
    Gate.{u} (c.emblem l) := by
  intro I U y r a v purse A _ _ _ _ P hot Z σ L hz ok
  subst Z
  obtain ⟨_,_,_,_,_,k,G,w,hk,⟨s,rfl⟩,fit⟩ := ok
  intro b hb
  obtain ⟨X,hx,d,rfl⟩ := k.costs hb
  intro fee x
  have same : (k.ward X hx G r U a purse G.views).fee d = fee := by
    rw [rad.fee hk X hx G G.views fit hot.valid purse d]
    apply congrArg voice
    funext x
    rw [← s.eq_loc]
  rw [← same]
  exact transfer ambi (bounce l) hot G hk fit X hx d x

end OAI.NumberTheory.Langlands.LatticeModifications.Ingress
