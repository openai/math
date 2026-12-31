module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Schedule

/-!
# Assays on a single peer

In a regular engine at pad zero, contexts with approaching width can be
compensated against one another, within one cube/assay (including away
from a removed foot). Thus it suffices for various tests of ordinary
motions to test on **one** peer context at a given width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {n : ℕ}

variable {p : Lamps M} (s : Station I)

namespace Peer

/-- Pay test on **some** ordinary context. -/
def Pay (x : Qty) (P Q : Plate p) {Y} {E : Battery M} (f : StepOp Y E) :=
  ∃ A m, OrdMark s x A m ∧ s.Open A ∧ Fits s A m Y ∧
    Ble s p m
      (fun i => f.push P i (A i) (A i ∪ Y i))
      (fun i => Q.wr i (A i ∪ Y i) (E i))

variable {Y : Fin n → I → Tokens} {E : Battery M}

/-- Koszul assay on **some** ordinary context (per layer). -/
def Test (x : Qty) (P Q : Vtx n → Plate p) (f : ∀ j, StepOp (Y j) E) :=
  ∀ k, ∃ A m, OrdMark s x A m ∧ s.Open A ∧ Fits s A m (full Y) ∧
    Small s p m (fun i => tooth f P Q i (fun v => A i ∪ fill Y v i) k)

variable [AddCommGroup D]

/-- Runs criterion on single peers. Use on plain increments at pad zero. -/
structure One (d : Duplex p D) (h : Heading D ι)
    (w : Qty) (b : D) (f : ∀ j, StepOp (Y j) E) : Prop where
  raises : d.Raises w b
  pay {x a} : d.zone x a → ∀ j c,
    Pay s x (d.cut a c) (d.cut (a+b) c) (f j)
  cube (x a) :
    (∀ v : Vtx n, h.live (x + level v • w) (a + level v • b)) →
      Test s x (fun v => d.hi (a + level v • b)) (fun v => d.lo (a + level v • b)) f

open Band

/-- Late assay on **some** signed context. -/
def Back (u : Duplex p D) (d : D) (x : Qty) (a b : D) (f : ∀ j, Op (Y j) E) :=
  ∀ k, 3 ≤ k →
    ∃ A m, ∃ r : ∀ i, Vtx (n+1) → Slip M i,
      Foot s x A m ∧ s.Open A ∧ Fits s A m (full Y) ∧
      let Z := fun i v => A i ∪ fill (gains Y) v i
      (∀ v, Away v → Auth s (fun i => Z i v) (fun i => r i v)) ∧
      Small s p m (fun i =>
        toothSigned
          (fun v => u.hi (yaw d a b v)) (fun v => u.lo (yaw d a b v))
          (ops f) i (Z i) (r i) k)

end Peer

/-- Plain increments. -/
def Quiet (Y : Fin n → I → Tokens) :=
  ∀ j, ∀ᶠ i in s.U.f, (Y j i).Plain

namespace Schedule

variable [AddCommGroup D]

/-- Schedule payment, signed contexts. -/
def Licensed (g : Schedule M D) (h : Heading D ι) (o : Office M D) :=
  ∀ {n : ℕ} (fee : Entry I D) {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E), SetUp s fee Y E → g.admits fee f →
      RunsFee s s.Open o.duo h fee.width fee.yaw (fun j => Op.ofStep (f j))

end Schedule

/-- Standard consequences of peer switching. -/
structure Duplex.Peer [AddCommGroup D] (d : Duplex p D) (h : Heading D ι) : Prop where
  runs {n : ℕ} {fee : Entry I D} {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E) :
    Schedule.SetUp s fee Y E → Quiet s Y →
      (RunsFee s s.Open d h fee.width fee.yaw (fun j => Op.ofStep (f j)) ↔
        Peer.One s d h fee.width fee.yaw f)
  late {n : ℕ} {fee : Entry I D} {Y : Fin n → I → Tokens} {E : Battery M}
    {z : D} {x : Qty} {a : D} (f : ∀ j, Op (Y j) E) :
    Schedule.SetUp s fee Y E →
    s.F.supports x →
    Band.Covers d.zone n z x a fee.width fee.yaw →
      (Band.Late s s.Open d z x a fee.yaw f ↔
        Peer.Back s d z x a fee.yaw f)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
