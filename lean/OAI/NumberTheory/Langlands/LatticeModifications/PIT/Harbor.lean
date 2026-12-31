module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.EdgePay
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun

/-!
# Harbor law: core engine deliveries at Ward

Interface isolating what works with anchors alone (no positive law).
A Ward has a kind of bounded squeezing assumption on all packets.
We leverage this and wage switches to validate arbitrary edict traffic.

`HarborCore` bundles downstream deliverables.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I D ι : Type} {M : Machine I}
variable (s : Station I) [AddCommGroup D]

namespace Office

/-- Washed launch step at any label where the
offset matches, for the band at relief d. -/
def Washes (o : Office M D) (h : Heading D ι)
    (d : D) (z : ι → ℚ) (l : Launch M D) :=
  ∀ x a, s.F.supports x → h.label x a = z →
    Band.Covers h.live l.n d x a l.fee.width l.fee.yaw →
      Band.Washes s s.Open o.toViewer o.duo l.fee l.q d x a

end Office

/-- Admitting a shot through a paying plate's claim; no live condition on
the target's label needed. -/
structure Voucher (s : Station I) (o : Office M D) (p : Sheet M.N D)
    (k : Bool) (P : Plate o.lamp) : Prop where
  parcel : FreeParcel s p
  white : s.F.White p.tag.width
  badge : ∃ m, Badge s p.box m
  pays : o.duo.Pays s p.tag.width p.tag.yaw P k

/-- Condition for tolerating a leak into a scalar image. -/
structure Leak (o : Office M D) (p : Sheet M.N D) (k : Bool) (t : Scalars o.lamp) : Prop where
  compat : Compat s t
  absorbs {x a} : o.duo.zone x a → ∀ c,
    OrdLE s (x+p.tag.width) ((o.duo.cut a c).push t) (o.duo.cut (a+p.tag.yaw) (c || k))

/-- Word selector: plain root of some packet term eventually. -/
def RootOf (A : I → Tokens) (p : Batch M.N) :=
  ∀ᶠ i in s.U.f, ∃ j, Principal (word ((p i).term j)) (A i)

/-- More flexible than a Voucher. The shot can be priced if **all** packet terms,
even reduced to their principals, blend sufficiently with ordinary cuts. -/
structure Invoice (o : Office M D) (p : Sheet M.N D) (k : Bool)
    (Q : Plate o.lamp) : Prop where
  parcel : FreeParcel s p
  nonneg : 0 ≤ p.tag.width
  raises : o.duo.Raises p.tag.width p.tag.yaw
  free {x a} : o.duo.zone x a → ∀ b, OrdFree s x (o.duo.cut a b)
  blend {x a} : o.duo.zone x a →
    ∀ A B m, OrdMark s x A m → s.Open A → RootOf s B p.box → Fits s A m B →
      ∀ b, Ble s o.lamp m
        (fun i => (o.duo.cut a b).product Q i (A i) (B i) (A i ∪ B i))
        (fun i => (o.duo.cut (a+p.tag.yaw) (b||k)).cut i (A i ∪ B i))

/-- Vacancy tested on a restricted inventory range and at marks
of any positive width. -/
def Patrol (scopeA : Range I) (p : Lamps M) {Y} (g : Coins M Y) :=
  ∀ {x} A m, Mark s x A m → scopeA A → Fits s A m Y →
    let f := fun i => kick p (g i) (A i)
    Small s p m (fun i => (f i).ker.obj) ∧ Small s p m (fun i => (f i).range.quot)

/-- Covered on opens. -/
def Watches {p : Lamps M} (x : Qty) (P : Plate p) {Y} (g : Coins M Y) :=
  ∀ A m, Mark s x A m → s.Open A → Fits s A m Y →
    let B := fun i => A i ∪ Y i
    ∀ r t, Auth s A r → Auth s B t →
      Ble s p m
        (fun i => P.signed i (B i) (t i))
        (fun i => (kick p (g i) (A i)).push (P.signed i (A i) (r i)))

theorem Covered.watches {s : Station I} {p : Lamps M} {x : Qty} {P : Plate p} {Y} {g : Coins M Y}
    (h : Covered s x P g) : Watches s x P g :=
  fun _ _ m o => h _ _ m o.spare

structure Harbor (o : Office M D) (h : Heading D ι) : Prop where
  rules {p} : Valuable s h p → o.Rules s p
  /-- Ordinary assays via single step. -/
  runs {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M} {fee : Entry I D}
      (f : ∀ j, StepOp (Y j) E) :
    Schedule.SetUp s fee Y E →
    WalksFee s o.duo h fee.width fee.yaw f →
      RunsFee s s.Open o.duo h fee.width fee.yaw (fun j => Op.ofStep (f j))
  invoice {p : Sheet M.N D} {k P} {r : Receipts M p.box} {f : Shot M p.box} :
    Invoice s o p k P → Receipts.Valid s.U r → Through s.U o.toViewer P f r →
    o.Pays s s.Open k p f
  leak {p : Sheet M.N D} {k P} {r : Receipts M p.box} {f : Shot M p.box} {t} :
    Invoice s o p k P → Receipts.Valid s.U r →
    Leak s o p k t →
    (∀ᶠ i in s.U.f, (o.map f i).range ≤ P.claim r i ⊔ ((t i).app _).range) →
    o.Pays s s.Open k p f
  patrol {Y} (g : Pulse M Y) (fee : Entry I D) :
    FreePulse s fee Y →
    Patrol s s.Open o.lamp (Pulse.coin g o.toViewer) →
    (∀ {x a}, o.duo.zone x a →
      ∀ c, Watches s x (o.duo.cut a c) (Pulse.coin g o.toViewer)) →
    (o.orders s s.Open h).Pulses s.U fee g
  schedule (p : Schedule M D) :
    p.Licensed s h o → o.Approves s s.Open h (p.orders s)
  pulse {Y} (g : Pulse M Y) (fee : Entry I D) :
    Rooted s o h fee g →
    (o.orders s s.Open h).Pulses s.U fee g
  emits (sun : Sun M) (d : D) (kill : Bool) :
    sun.Pays s h o d kill →
    sun.Emits s.U (o.orders s s.Open h) d kill

/-- Validation and late checks for an edict. -/
structure HarborWrites (e : Edict M D ι) (o : Office M D) : Prop where
  laws : o.Laws e
  late (l : Launch M D) (d : D) (z : ι → ℚ) :
    (∃ a b, l.OK e a b) → e.head.eff d →
    o.Washes e.st e.head d z l → o.Late e d z l

class HarborCore : Prop where
  reckon {I : Type} {M : Machine I} {s : Station I} {B} {p : Lamps M} :
    Anchor s p B → Reckons s p
  harbor {I D ι : Type} {M : Machine I} {s : Station I}
      [AddCommGroup D] {o : Office M D} {h : Heading D ι} {B} :
    Ward s o.duo h B → h.Valid s.F → Harbor s o h
  write {I D ι : Type} {M : Machine I} [AddCommGroup D] {o : Office M D}
      {e : Edict M D ι} {B} :
    Ward e.st o.duo e.head B → e.Basic →
    o.Approves e.st e.st.Open e.head e.toOrders → HarborWrites e o

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
