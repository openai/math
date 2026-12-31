module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Bonus
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeDepot
public import OAI.NumberTheory.Langlands.Twine
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Band.TesterBand

/-!
# Wage ledger

Upper ABI for wage analysis.

* report: one tape
* carriage: a step earns
* cubic: Koszul test on an ordinary tile
* static: ordinary tile with stationary wire and changing prices
* slab: late Koszul test on a signed tape with a price comparison axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open PIT Supply Filter Cube
open scoped Ac Topology

variable {I σ : Type} {M : Machine I}

/-- Station trim inherited on subwords. -/
def Lax (s : Station I) :=
  ∀ A B : I → Tokens, (∀ᶠ i in s.U.f, A i ⊆ B i) → s.trim B → s.trim A

/-- No barrier for combining subwords. -/
structure Mild (s : Station I) : Prop where
  pad : 0 ≤ s.pad
  lax : Lax s
  union : ∀ A B : I → Tokens, s.trim A → s.trim B → s.trim (fun i => A i ∪ B i)

variable {s : Station I} {p : Lamps M} {O : Orchard σ} {H : Type} [AddCommGroup H]
variable (q : Annual s p O H)

namespace Annual

/-- Standing hypotheses for wage analysis. -/
structure Ready : Prop extends q.Valid where
  sound : O.Sound
  good : ∀ᶠ i in s.U.f, (p i).Good

def Goesν (s : Station I) (A : I → Tokens) (m : I → Marker) (P Q : Plate p) :=
  Ble s p m (fun i => P.cut i (A i)) (fun i => Q.cut i (A i))

def income (h) (A : I → Tokens) :=
  q.rate * (q.W * O.gross (q.z h A))

/-- One ordinary tape report. -/
structure Report (h A m) : Prop where
  anti (a b) : O.Valid a → O.Valid b → a ≤ b →
    Goesν s A m (q.plate h b) (q.plate h a)
  kill (a) : O.Valid a → Goesν s A m ((q.plate h a).push p.τ) (q.lo h a)
  quote (a) : O.Live (q.z h A) a →
    Tendsto (plateQuote s (q.plate h a) (q.lo h a) A m) s.U.f (𝓝 (q.income h A))

def Pushes {Y} {E : Battery M} (h) (A B : I → Tokens)
    (m) (f : StepOp Y E) (j : H) (b : O.Fee) :=
  ∀ a, O.Valid a → O.Valid (a+b) →
    Ble s p m
      (fun i => f.push (q.plate h a) i (A i) (B i))
      (fun i => (q.plate (h+j) (a+b)).wr i (B i) (E i))

def RawSmall (m : I → Marker) (X : ∀ i, (p i).C) :=
  (q.cash m).pays (fun i => len _ (X i)) 0

/-- Signed vertex obligations. -/
structure Signed (h : H) (A : I → Tokens) (m : I → Marker) (r : ∀ i, Slip M i) : Prop where
  ok : q.VQual h A
  mark : ∃ w, Mark s w A m
  spare : RoleSpare s.U A
  receipt : Auth s A r

variable {n : ℕ} {ρ : Type} {P : Orchard ρ} (R : P.Road O)

/-- Tiles with no cap. -/
abbrev Net (n : ℕ) := Tile (R.yard ⊤ ⊤) n

variable {R}

/-- Horizontal axis leaving vertex u. -/
def Hopped (T : Net R n) (h : Vtx n → H) (A : Vtx n → I → Tokens) (m : I → Marker)
    (t : Fin n) {Y : I → Tokens} (x : Button M Y) :=
  ∃ (e : P.Note) (j : H), T.axis t = some e ∧ q.Voucher x R j e.x e.a ∧
    ∀ u v, Step u v t → T.Has u → h v = h u + j ∧ Later s (A u) Y (A v) m

def high (T : Net R n) (h : Vtx n → H) (v : Vtx n) :=
  q.plate (h v) (T.a v)

def low (T : Net R n) (h : Vtx n → H) (v : Vtx n) :=
  q.plate (h v) (addC (T.a v) T.W)

variable (R)

/-- Ordinary cubic test on an orchard road. -/
def Cubic :=
  ∀ {n} (T : Net R n), T.Pairable →
    ∀ h A m, (∀ v, T.Has v → q.Post (h v) (A v) m ∧ T.z v = q.z (h v) (A v)) →
    ∀ {Y : Fin n → I → Tokens} {E : Battery M}
      (f : ∀ j, StepOp (Y j) E) (x : ∀ j, Button M (Y j)),
      Plays s f x → (∀ j, q.Hopped T h A m j (x j)) →
    ∀ k, T.At k →
      q.RawSmall m (fun i => tooth f (q.high T h) (q.low T h) i (fun v => A v i) k)

/-- Static test (all axes compare prices). -/
def Flat :=
  ∀ {n} (T : Net R n), T.Pairable → (∀ j, T.axis j = none) →
    ∀ h A m, q.Post h A m → (∀ v, T.Has v → T.z v = q.z h A) →
    ∀ k, T.At k → q.RawSmall m (fun i =>
      gap (fun _ => (p i).eval (M.V i (A i))) (fun _ _ _ => aid _)
        (fun v => (q.high T (fun _ => h) v).cut i (A i))
        (fun v => (q.low T (fun _ => h) v).cut i (A i)) k)

/-- Signed slab test, first axis static. -/
def Slab :=
  ∀ {n} (T : Net R (n+1)), T.Pairable → T.axis 0 = none →
    ∀ h A m (r : ∀ i, Vtx (n+1) → Slip M i),
      (∀ v, T.Has v → q.Signed (h v) (A v) m (fun i => r i v) ∧ T.z v = q.z (h v) (A v)) →
      (∀ u v, Step u v 0 → T.Has u → h v = h u ∧ A v = A u) →
    ∀ {Y : Fin n → I → Tokens} {E : Battery M}
      (f : ∀ j, StepOp (Y j) E) (x : ∀ j, Button M (Y j)),
      (∀ j, ∀ᶠ i in s.U.f, (Y j i).Plain) →
      Plays s f x → (∀ j, q.Hopped T h A m j.succ (x j)) →
    ∀ k, T.At k →
      Small s p m (fun i => toothSigned (q.high T h) (q.low T h)
        (Band.ops fun j => Op.ofStep (f j)) i (fun v => A v i) (r i) k)

def Squeezed :=
  ∀ a, O.Valid a → ∀ x y : Qty, Squeeze s x y (q.plate 0 a) (q.plate 0 a)

/-- Fixed snow bound (for converting receipt independence to Hat). -/
def Roofed :=
  ∀ a, O.Valid a → ∃ n : ℕ, ∀ A m, q.Post 0 A m →
    q.Goes A m (blanket p (fun _ => n)) (q.plate 0 a)

def stages (p : Lamps M) {Y : I → Tokens} (g : Coins M Y) (i : I) (A B : Tokens) :=
  (p i).eye.map (put M i A (Y i) B (g i))

/-- Mixed coin microscope: passive readers through a trim earn, so a
turned active coin through that trim earns. Ordinary endpoints. -/
structure CoinMic {Y : I → Tokens} (g : Coins M Y) (j : H) (b : O.Fee)
    (h A B m) : Prop where
  carry (a) : O.Valid a → O.Valid (a+b) →
    Ble s p m
      (fun i => (stages p g i (A i) (B i)).push (q.shelf h A a i))
      (q.shelf (h+j) B (a+b))
  mono (a) : O.Live (q.z h A) a → O.Live (q.z (h+j) B) (a+b) →
    Ble s p m
      (fun i => q.shelf h A a i ⊓
        (stages p g i (A i) (B i)).pull ((q.lo (h+j) (a+b)).cut i (B i)))
      (fun i => (q.lo h a).cut i (A i))
  epi (a) : O.Live (q.z h A) a → O.Live (q.z (h+j) B) (a+b) →
    O.gross (q.z (h+j) B) ≤ O.gross (q.z h A) →
    Ble s p m
      (q.shelf (h+j) B (a+b))
      (fun i => (stages p g i (A i) (B i)).push (q.shelf h A a i) ⊔
        (q.lo (h+j) (a+b)).cut i (B i))

variable {R}

/-- A string of atomic motions of fixed length in the Era or station.
Atomic increments all have this width; no other homogeneity required.
Passages among the atoms stay active. -/
def Spans (j : H) (n : ℕ) :=
  ∀ h, q.active h → q.active (h+n • j) → ∀ k ≤ n, q.active (h+k • j)

abbrev Permit (M : Machine I) := ∀ i, (M.book i).Authorization

def Twist (s : Station I) (g : Permit M) (n : ℕ) {Y} (x : Button M Y) :=
  ∀ᶠ i in s.U.f, (M.book i).Twisted (g i) n (Y i) (x i)

/-- Atomic property on subwords. -/
def Bits (s : Station I) (g : Permit M) (Y : I → Tokens)
    (p : ∀ Z, Button M Z → Prop) :=
  ∀ Z (z : Button M Z), (∀ᶠ i in s.U.f, Z i ⊆ Y i ∧ g i (Z i) (z i)) → p Z z

structure Braided (g : Permit M) (w : Qty) (j : H) (n : ℕ)
    {Y} (x : Button M Y) : Prop where
  twist : Twist s g n x
  steps : Bits s g Y fun Z _ => Supply.HasWidth s.U s.F Z w ∧ ∀ᶠ i in s.U.f, (Z i).Plain
  nonneg : 0 ≤ w
  spans : q.Spans j n


/-- Twist claim: earn and detect. -/
structure Twines (g : Permit M) (j : H) (n : ℕ) {Y} (x : Button M Y) : Prop where
  earn (b) :
    (Bits s g Y fun _ z => q.Earns z j b) → q.Earns x (n • j) (n • b)
  detects (b) :
    (Bits s g Y fun _ z => q.Earns z j b ∧ q.Detects z j b) → q.Detects x (n • j) (n • b)
  voucher {ρ : Type} {P : Orchard ρ} (R : P.Road O) :
    P.Sound → ∀ d b, (Bits s g Y fun _ z => q.Voucher z R j d b) →
      q.Voucher x R (n • j) (n • d) (n • b)
  license {ρ : Type} {P : Orchard ρ} (R : P.Road O) :
    P.Sound → ∀ d b, (Bits s g Y fun _ z => q.License z R j d b) →
      q.License x R (n • j) (n • d) (n • b)

structure Ledger : Prop where
  report {h A m} : q.Post h A m → q.Report h A m
  carriage {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M}
      {f : ∀ t, StepOp (Y t) E} {x : ∀ t, Button M (Y t)} :
    Plays s f x →
    ∀ t j b, q.Earns (x t) j b →
    ∀ h A B m, q.Post h A m → q.Post (h+j) B m → Later s A (Y t) B m →
      q.Pushes h A B m (f t) j b
  small {m X} : q.RawSmall m X → Small s p m X
  ble {m : I → Marker} {V : Battery M} {F L : ∀ i, (p i).Cut (V i)} :
    q.Incl m F L → Ble s p m F L
  cubic {ρ : Type} {P : Orchard ρ} (R : P.Road O) : q.Cubic R
  flat {ρ : Type} {P : Orchard ρ} (R : P.Road O) : q.Flat R
  slab {ρ : Type} {P : Orchard ρ} (R : P.Road O) : Lax s → q.Capped → q.Slab R
  roofed : q.Whole → q.Roofed
  mic {Y : I → Tokens} {D E : Battery M}
      {t : ∀ i, Mor (D i) (M.V i (Y i) ⊗ₒ E i)} {g : Coins M Y} {j : H} {b : O.Fee} :
    (∀ᶠ i in s.U.f, (q.G i).Floats (E i)) →
    (∀ᶠ i in s.U.f, TurnedVia (g i) (t i)) →
    (∀ x : Button M Y, (∀ᶠ i in s.U.f, (q.G i).Reads (E i) (t i) (x i)) → q.Earns x j b) →
    ∀ h A B m, q.Post h A m → q.Post (h+j) B m → Later s A Y B m → q.CoinMic g j b h A B m
  twines {g w j n Y} {x : Button M Y} :
    Mild s → q.Braided g w j n x → q.Twines g j n x

end Annual

class WageKit : Prop where
  ledger {I σ H : Type} {M : Machine I} {s : Station I} {p : Lamps M} {O : Orchard σ}
    [AddCommGroup H] {q : Annual s p O H} : q.Ready → q.Ledger

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
