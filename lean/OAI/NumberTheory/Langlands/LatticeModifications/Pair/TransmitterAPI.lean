module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Batch

/-!
# The sensor transmitter

P5 determinant detection, from pairing to low-cut detection columns.
Here we specify a quantitative station-level theorem *after* pairing is
set up. This file gives its interface.

The downstream conclusion uses a finite list of sensors (arrows from the
one-wire seed). A column is built by precomposition with endomorphisms of
an external battery, one per sensor. Nothing about the targets is required
except positivity on the reading grid. The conclusion detects a given
charge by the difference of two low cuts, with a quantitative phase gap.

The input `Receives` says that contact through a partition
(at finitely many atom widths) can be seen up to a small absolute lost
length by finitely many rectangle tests coming from these sensors.

Importantly, the bound on the lost length does **not** need to anticipate
how many sensors there are. The detection gap may scale down with the number
of sensors or cells, but we scale the phase error down along with it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

universe u v
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

/-- Sensor arrow. -/
abbrev Sensor (b : Base S) := Request b (tUnit S)

/-- Normalize a seed to a battery. -/
def Base.cell (b : Base S) (s : S) (h : len S s = 1) :
    IsoA (b.w s) (b.w (tUnit S)) :=
  (b.w.iso (tRUnit s).symm).trans (b.insert s _ h)

/-- Coherence on spectator maps. -/
def Base.Natural (b : Base S) : Prop :=
  ∀ s h {a a'} (f : Mor a a'),
    (b.insert s a h).hom ≫ₐ b.w.map f =
    b.w.map (s ◁ₐ f) ≫ₐ (b.insert s a' h).hom

variable {I : Type} [Finite I] {b : Base S}

/-- Column arrow. -/
def column (u : I → Sensor b) {s : S} (h : len S s = 1) (f : I → Mor s s) :
    Mor (b.w s) (bipro fun i => (u i).tgt) :=
  bipro.lift fun i => b.w.map (f i) ≫ₐ (b.cell s h).hom ≫ₐ (u i).arrow

/-- Detection by two columns with the same spectator battery. -/
def Transmits (u : I → Sensor b) (P : Price b.cat) (χ : b.cat → ℂ)
    (a e : ℝ) : Prop :=
  ∃ (s : S) (h : len S s = 1) (f g : I → Mor s s),
    Gap P (column u h f) e ∧ Gap P (column u h g) e ∧
    a ≤ ‖χ (low P (column u h f)) - χ (low P (column u h g))‖

variable {x : Hall.{u} S} {y : Hall.{v} S}

/-- Sensor readings on the grid (without the right unit wire). -/
def Sensor.Reads (g : Booth x) (u : Sensor x.toBase)
    (r : ∀ i, Sb (g.station.wire i)) : Prop :=
  g.station.grid.Pos u.tgt ∧
  ∀ i, (g.station.seed.output u.arrow i).ker =
    x.real.sub ((tRUnit _).hom.pull (r i))

/-- A rectangular kernel (parameters are the kernels of the two
separate tests). -/
def rectKer {X Y : S} (r : Sb X) (t : Sb Y) : Sb (X ⊗ₒ Y) :=
  (tRight Y).sub r ⊔ (tLeft X).sub t

variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Deal

/-- Reception at the second booth's distinguished box against
every label of the first booth, up to length error `e`.
Each sensor comes with a rectangular partner on the second side.
We consider the intersection of the rectangular kernels.
A version with separate finite lists for each cell can be converted
to this one by pulling back each partner kernel along the projection. -/
def Receives (d : Deal x y M) (g : Booth x) (h : Booth y)
    (u : I → Sensor x.toBase) {Ω : M} (p : Finpartition Ω) (e : ℝ) : Prop :=
  ∃ (r : I → ∀ i, Sb (g.station.wire i))
    (t : I → Sb (h.station.box ⊗ₒ reg S p.parts)),
      (∀ i, Sensor.Reads g (u i) (r i)) ∧
      ∀ j, (len S).sbDist ((d.pad g h p).masks j h.shape.box)
        (meet fun i => rectKer (r i j) (t i)) ≤ e

/-- Uniform hypotheses for transmission on station.
The desired numeric non-smallness `c` is specified absolutely;
the output will allow for dilution to a battery. -/
structure Receiver (bank : Bank S) (d : Deal x y M) (g : Booth x) (h : Booth y)
    (χ : x.cat → ℂ) (ψ : y.cat → ℂ) (u : I → Sensor x.toBase)
    {Ω : M} (p : Finpartition Ω) (K c B ε : ℝ) : Prop where
  accounts : d.Accounts bank
  left : g.Good
  right : h.Good
  natural : x.toBase.Natural
  shift : LinearShift x.cat
  phase (s) : g.price.High (-1/8) (x.cat.unpack (x.w s))
  quote : ∃ k l, k ≤ K ∧ l ≤ K ∧ CQuotes bank g χ k ∧ CQuotes bank h ψ l
  detected : c ≤ ‖d.ink bank Ω χ ψ‖
  capacity : len S (h.station.box ⊗ₒ reg S p.parts) ≤ B
  count : Nat.card I ≤ B
  error : d.error g h p ≤ ε
  receives : Receives d g h u p ε

end Deal

/-- Consequence theorem interface: non-small pairing and accurate sensing
give detection columns. The input precision ε can be chosen first;
the output gap a is allowed to depend further on the sizes bound B.
But we can ask at the start that the error in the cone gap be an
arbitrarily small multiple of the output detection gap. -/
class TransmitterAPI : Prop where
  transmit (s t : Format) {K c δ : ℝ} (hK : 0 < K) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℝ, ∃ a : ℝ, 0 < a ∧
      ∀ {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
        [AllLengths S] {x : Hall.{u} S} {y : Hall.{v} S}
        {M : Type} [GeneralizedBooleanAlgebra M] {I : Type} [Finite I]
        {bank : Bank S} {d : Deal x y M} {g : Booth x} {h : Booth y}
        {χ ψ} {u : I → Sensor x.toBase} {Ω : M} {p : Finpartition Ω},
        g.shape = s → h.shape = t →
        Deal.Receiver bank d g h χ ψ u p K c B ε →
        Transmits u g.price χ a (δ * a)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
