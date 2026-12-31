module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Duplex
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# Movement check

Criterion for permitting motions. Each axis pays the fee; also
a layer test. Sufficient to test starting from a positive marked word
(including signed ones). The test accounts for receipts, and is only
required on words in an allowed range (e.g., leaving spare roles).

The motion is specified in simple form: disjoint word gains along the
axes, same column for every edge in an axis, on the pedestal. Columns
are for the chosen viewer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube Insert
open scoped Ac

variable {I D ι : Type} {M : Machine I} {n : ℕ}

/-- Active insertion operation with a pedestal. -/
def Op (Y : I → Tokens) (E : Battery M) :=
  ∀ i, (M.bench i).Arr (E i) (M.V i (Y i) ⊗ₒ E i)

namespace Op
variable {Y : I → Tokens} {E : Battery M} (f : Op Y E)

abbrev val (i) := (show ∀ i, (M.bench i).Arr (E i) (M.V i (Y i) ⊗ₒ E i) from f) i

def ofStep (u : StepOp Y E) : Op Y E :=
  fun i => (M.bench i).F.map (u.val i)

def act (i) (A B) : (M.bench i).Arr (M.V i A ⊗ₒ E i) (M.V i B ⊗ₒ E i) :=
  (M.bench i).A.wl (M.V i A) (f.val i) ≫ₐ
    (M.bench i).F.map ((tAssoc _ _ _).inv ≫ₐ
      (M.book i).mul A (Y i) B ▷ₐ E i)

def spin (p : Lamps M) (i : I) (A B) :=
  (p i).eye.map (f.act i A B)

/-- As a carrier. -/
def asCar (i : I) :
    Car (M.R i) (M.bench i).A (deg (Y i)) (E i) (E i) :=
  Car.mk (f.val i ≫ₐ (M.bench i).F.map (tBraid _ _).hom)

end Op

variable (s : Station I) (q : Motion M n)

@[instance_reducible] def ped : Battery M := fun i => (q i).ped

/-- The given viewer sees each edge as its specified op. -/
def Executes (v : Viewer M) {Y : Fin n → I → Tokens}
    (f : ∀ j, Op (Y j) (ped q)) :=
  ∀ᶠ i in s.U.f, ∀ a b (e : Edge a b),
    ∃ h : deg (Y e.step.choose i) = (q i).gain b - (q i).gain a,
      (q i).act (v.mask i) e.le =
        ((f e.step.choose).asCar i).regrade h

/-- Word increments realizing gain. -/
structure Radii (fee : Entry I D) (Y : Fin n → I → Tokens) : Prop where
  nonneg : 0 ≤ fee.width
  approaches : Approaches s.U s.F fee.year fee.width
  disj : ∀ᶠ i in s.U.f, Pairwise (fun j k => Disjoint (Y j i) (Y k i))
  pay : ∀ j, ∀ᶠ i in s.U.f, (Y j i).width = fee.year i
  gain : ∀ᶠ i in s.U.f, ∀ a, (q i).gain a = deg (fill Y a i)

/-- Receipts valid over a series of words. -/
def Auth (A : I → Tokens) (r : ∀ i, Slip M i) :=
  ∀ᶠ i in s.U.f, (r i).Valid (A i)

variable {p : Lamps M}

def Plate.signedWr (P : Plate p) (i : I) (A : Tokens) (r : Slip M i) (E : M.N i) :=
  (p i).wr (P.signed i A r) E

abbrev Range (I : Type) := (I → Tokens) → Prop

variable (scopeY : Range I)

def SignedPay (x : Qty) (P Q : Plate p) {Y} {E : Battery M} (f : Op Y E) :=
  ∀ A m, Mark s x A m → scopeY A → Fits s A m Y →
    ∀ r t, Auth s A r → Auth s (fun i => A i ∪ Y i) t →
      Ble s p m
       (fun i => (f.spin p i (A i) (A i ∪ Y i)).push (P.signedWr i (A i) (r i) (E i)))
       (fun i => Q.signedWr i (A i ∪ Y i) (t i) (E i))

variable {Y : Fin n → I → Tokens} {E : Battery M}

def toothSigned (P Q : Vtx n → Plate p) (f : ∀ j, Op (Y j) E)
    (i : I) (D : Vtx n → Tokens) (r : Vtx n → Slip M i) (k : ℕ) :=
  gap _ (fun a b e => (f e.step.choose).spin p i (D a) (D b))
    (fun a => (P a).signedWr i (D a) (r a) (E i))
    (fun a => (Q a).signedWr i (D a) (r a) (E i)) k

def SignedKS (x : Qty) (P Q : Vtx n → Plate p) (f : ∀ j, Op (Y j) E) :=
  ∀ A m, Mark s x A m → scopeY A → Fits s A m (full Y) →
    ∀ r : ∀ i, Vtx n → Slip M i, (∀ a, Auth s (fun i => A i ∪ fill Y a i) (fun i => r i a)) →
      ∀ k, Small s p m (fun i => toothSigned P Q f i (fun a => A i ∪ fill Y a i) (r i) k)

variable [AddCommGroup D]

structure RunsFee (d : Duplex p D) (h : Heading D ι)
    (w : Qty) (b : D) (f : ∀ j, Op (Y j) E) : Prop where
  raises : d.Raises w b
  pay {x a} : d.zone x a → ∀ j c,
    SignedPay s scopeY x (d.cut a c) (d.cut (a+b) c) (f j)
  cube (x a) :
    (∀ v : Vtx n, h.live (x + level v • w) (a + level v • b)) →
      SignedKS s scopeY x (fun v => d.hi (a + level v • b))
        (fun v => d.lo (a + level v • b)) f

variable {q}

/-- A signed-word movement criterion. -/
def Endorsed (v : Viewer M) (d : Duplex v.lamp D) (h : Heading D ι)
    (fee : Entry I D) (q : Motion M n) :=
  ∃ Y, Radii s q fee Y ∧ Allowed s.U s.K s.F (full Y) ∧ scopeY (full Y) ∧
    ∃ f : ∀ j, Op (Y j) (ped q),
      Executes s q v f ∧ RunsFee s scopeY d h fee.width fee.yaw f

/-- Easier sufficient payment criterion for motions by plain-word steps.
All tests on ordinary words. -/
structure WalksFee (d : Duplex p D) (h : Heading D ι)
    (w : Qty) (b : D) (f : ∀ j, StepOp (Y j) E) : Prop where
  plain : ∀ j, ∀ᶠ i in s.U.f, (Y j i).Plain
  raises : d.Raises w b
  pay {x a} : d.zone x a → ∀ j c,
    OrdPay s x (d.cut a c) (d.cut (a+b) c) (f j)
  cube (x a) :
    (∀ v : Vtx n, h.live (x + level v • w) (a + level v • b)) →
      OrdKS s x (fun v => d.hi (a + level v • b)) (fun v => d.lo (a + level v • b)) f

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
