module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.GateSequences
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.ProtectedRegister


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Filter
open scoped Classical

variable {ι : Type} {X : Reg ι}

def width (L : ℕ) (X : Reg ι) (i : ι) : ℕ :=
  padicValNat L (Fintype.card (X i))

/-- Carry at composite radix. Extra digits go into the cold wire part.
For the sought prime-radix guarantee `carry` is simply zero. -/
def carry (L : ℕ) (i : ι) (X Y : Reg ι) : ℕ :=
  width L (X.prod Y) i - (width L X i + width L Y i)

/-- Temperature inventory expanded to individual digits. -/
def inventory (L : ℕ) (i : ι) : {X : Reg ι} → Cable X → Multiset ℝ
  | _, .O X => .replicate (width L X i) 0
  | _, .wire X t => .replicate (width L X i) (t i)
  | _, .tensor (X := X) (Y := Y) b c =>
      inventory L i b + inventory L i c + Multiset.replicate (carry L i X Y) 0
  | _, .perm _ b => inventory L i b

/-- Palette (through-index temperature prescriptions), omitting O wires. -/
def greens : {X : Reg ι} → Cable X → Finset (ι → ℝ)
  | _, .O _ => ∅
  | _, .wire _ t => {t}
  | _, .tensor b c => greens b ∪ greens c
  | _, .perm _ b => greens b

/-- Desired inventory after padding, and available palette of temperatures. -/
structure Order (ι : Type) where
  total : ι → Multiset ℝ
  shelf : Finset (ι → ℝ)

/-- Default order: literally concatenation. -/
def standard (L : ℕ) (es : List (Cable X)) : Order ι where
  total i := (es.map (inventory L i)).sum
  shelf := insert 0 (es.toFinset.biUnion greens)

/-! ## InputBounds criteria -/

structure Table (d : EvaluationScale ι) (n : ℕ) (es : List (Cable X)) : Prop where
  nonempty : es ≠ []
  stage : ∀ b ∈ es, d.Stage n b
  count : es.length ≤ n

/-- Digit count added for padding. -/
def addendum (L : ℕ) (X : Reg ι) (o : Order ι) (i : ι) : ℕ :=
  (o.total i).card - width L X i

/-- Budget and eligibility of the order. -/
structure Open (d : EvaluationScale ι) (m : ℕ) (es : List (Cable X)) (o : Order ι) : Prop where
  includes : ∀ i, ∀ b ∈ es, inventory d.L i b ≤ o.total i
  shelf : ∀ i, ∀ x ∈ o.total i, ∃ t ∈ o.shelf, t i = x
  size : o.shelf.card ≤ m
  price : ∀ t ∈ o.shelf, ∀ i, |t i| ≤ m * d.k
  crew : ∀ᶠ i in d.ℓ,
    (d.step i)^2 * Real.log ((d.L : ℝ) ^ addendum d.L X o i) ≤ m * (d.R / d.k)^2
  trivial : d.L ≤ 1 → ∀ i, o.total i = 0

/-- Order-criterion budget for the standard order. -/
def mark (n : ℕ) : ℕ := (n * 2^n + 1) + n * n + n

/-- Output budget for the pad. -/
def budget (n m : ℕ) : ℕ := (m + 1)^n + m

/-! ## Response -/

structure Slot (X : Reg ι) where
  reg : Reg ι
  temp : Cable X → ι → ℝ
  key : ι → ℝ

def reg : List (Slot X) → Reg ι
  | [] => .const ι Unit
  | s :: l => s.reg.prod (reg l)

def pad : (l : List (Slot X)) → Cable X → Cable (reg l)
  | [], _ => .O _
  | s :: l, b => (Cable.wire s.reg (s.temp b)).tensor (pad l b)

/-- A common system of slots and layout-permutation gates. -/
structure Tray (X : Reg ι) where
  slots : List (Slot X)
  gate : Cable X → Cable X → ∀ i, Equiv.Perm (X i × reg slots i)

abbrev Tray.F (p : Tray X) : Reg ι := reg p.slots
abbrev Tray.pad (p : Tray X) (b : Cable X) : Cable p.F := SortedPadding.pad p.slots b
abbrev Tray.whole (p : Tray X) (b : Cable X) : Cable (X.prod p.F) := b.tensor (p.pad b)

def added (L : ℕ) (l : List (Slot X)) (i : ι) (b : Cable X) : Multiset ℝ :=
  (l.map (fun s => Multiset.replicate (width L s.reg i) (s.temp b i))).sum

/-- Simultaneously processing every entry in `es`, meets specified inventory,
slots sorted (use slots in key order; keys needn't be distinct).
Filled layouts identical up to the specified permutations. -/
structure Filled (d : EvaluationScale ι) (k : ℕ) (es : List (Cable X))
    (o : Order ι) (p : Tray X) : Prop where
  length : p.slots.length ≤ k
  shelf : ∀ b ∈ es, ∀ s ∈ p.slots, s.temp b ∈ o.shelf
  sorted (i : ι) (s) (hs : s ∈ p.slots) (s') (hs' : s' ∈ p.slots)
      (h : s.key i ≤ s'.key i)
      (h1 : 0 < width d.L s.reg i) (h2 : 0 < width d.L s'.reg i) :
    ∀ b ∈ es, s.temp b i ≤ s'.temp b i
  meets : ∀ i, ∀ b ∈ es, inventory d.L i b + added d.L p.slots i b = o.total i
  size (i : ι) : Fintype.card (p.F i) = d.L ^ addendum d.L X o i
  stage : ∀ b ∈ es, d.Stage k (p.pad b)
  layout : ∀ b ∈ es, ∀ c ∈ es, ∀ step i,
    ((p.whole b).perm (p.gate b c)).layout step i = (p.whole c).layout step i
  units : ∀ s ∈ p.slots, ∀ i, Fintype.card (s.reg i) = d.L ^ width d.L s.reg i

def WillFill (L : ℕ) (es : List (Cable X)) (o : Order ι) (p : Tray X) : Prop :=
  ∀ (d : EvaluationScale ι) (n m : ℕ), d.L = L → Table d n es → Open d m es o →
    Filled d (budget n m) es o p

/-- The prescription, depending only on radix, input list, order. -/
def pack (L : ℕ) (es : List (Cable X)) (o : Order ι) : Tray X :=
  letI : Nonempty (Tray X) := ⟨⟨[], fun _ _ _ => .refl _⟩⟩
  Classical.epsilon (WillFill L es o)

/-! ## Statement -/

structure Claim : Prop where
  open_standard {ι : Type} {X : Reg ι} {d : EvaluationScale ι} {n : ℕ} {es : List (Cable X)}
    (t : Table d n es) :
    Open d (mark n) es (standard d.L es)
  filled {ι : Type} {X : Reg ι} {d : EvaluationScale ι} {n m : ℕ} {es : List (Cable X)} {o : Order ι}
    (t : Table d n es) (r : Open d m es o) :
    Filled d (budget n m) es o (pack d.L es o)
  div {ι : Type} {X : Reg ι} {d : EvaluationScale ι} {n : ℕ} {es : List (Cable X)}
    (t : Table d n es) :
    DivPow (pack d.L es (standard d.L es)).F X
  inventory_card {ι : Type} {X : Reg ι} (L : ℕ) (i : ι) (b : Cable X) :
    (inventory L i b).card = width L X i

end OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding
