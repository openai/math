module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Deal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Certification
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Profiles

/-!
# The finite relay with banks

Glue an entropy relay to a family of ideal meters. A purchase
is a context in each meter, realized by a finite set of readings.
The crucial condition on these readings is this:

Given target candidates reading them, their transfer may not
yet read the requested probes in zoom. But one can *repair*
the transfer candidate at price at most the purchase fee.
Moreover repairs can be sequenced freely: a strengthening of
the transfer can itself be strengthened further at the same fee.

Hence purchases add; this will give the meter Web on which to
run the finite pulses.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT

variable {G : Geo finiteKit} {A : L}

/-- Not increasing outgoing displacements. -/
def Maintains (y x : State G A) : Prop :=
  ∀ (X : AL) (f : Lab.Map A X.lab) (z), disp X f y z ≤ disp X f x z

/-- `y` strengthens `x` if, moreover, squared distances to low testers
(tensoring an arbitrary spectator) increase by at most O(1).
This will preserve the fee estimates for additional repairs. -/
structure Strengthens (y x : State G A) : Prop where
  maint : Maintains y x
  error : ∃ C : ℝ, ∀ {B : L} (z : State G B) {w}, LowAll w 0 →
    dist (y ⊗ₑ z) w ^ 2 ≤ dist (x ⊗ₑ z) w ^ 2 + C

structure Network (ι : Type) where
  b : Option ι → Bank
  send {A : L} : (∀ i, State (b (some i)).geo A) → State (b none).geo A
  p : Nat.Primes
  c : ℝ
  R : ℝ
  δ : ℝ

namespace Network

variable {ι : Type} (N : Network ι)

abbrev src (i : ι) := N.b (some i)
abbrev dst := N.b none
abbrev Candidates (A : L) := ∀ i, State (N.src i).geo A
abbrev GoalState (A : L) := State N.dst.geo A

abbrev relay : Relay ι where
  geo i := (N.b i).geo
  c := N.c
  transfer := N.send

def Offer (C : ∀ i, Ctx (N.b i)) (fee : ℝ) : Prop :=
  ∃ Q : ∀ i, Set (Test (N.b i).geo),
    (∀ i, Supported (used Set.univ) (Q i)) ∧
    (∀ i, C i = allTests (N.b i) (Q i)) ∧
    ∀ (X : L) (draw : X → Ω) (x : N.Candidates X) (y : N.GoalState X),
      (∀ i, LowAll (x i) 0) →
      (∀ i, Actual (x i) draw (Q (some i))) →
      LowAll y 0 → Strengthens y (N.send x) →
      ∃ z, Strengthens z y ∧ Actual z draw (Q none) ∧ cost N.δ z ≤ cost N.δ y + fee

def web : Web where
  Lab := Option ι
  z := none
  B := N.b
  p := N.p
  c := N.c
  R := N.R
  δ := N.δ
  buy := N.Offer

structure Law : Prop where
  disp_le {A : L} (x : N.Candidates A) (B : AL) (f : Lab.Map A B.lab)
      (z : N.Candidates B.lab) {r : ℝ} :
    (∀ i, disp B f (x i) (z i) ≤ r) → disp B f (N.send x) (N.send z) ≤ r
  cost_le {A : L} (x : N.Candidates A) {P : ℝ} :
    (∀ i, cost N.δ (x i) ≤ P) → cost N.δ (N.send x) ≤ P
  shade (A : AL) {p} (hp : Reg p) :
    N.send (fun i => ((N.src i).shade A p).state) = (N.dst.shade A p).state

end Network
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
