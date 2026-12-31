module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import OAI.NumberTheory.Langlands.Spigot
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Usage
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

@[expose] public section
noncomputable section

/-!
# Tests on words, and marker banks

Syntax for the positive law. Each bank supplies many markers of the
same nominal shape. Earlier/later than words is in kit speed order.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

def Tokens.widthR (A : Tokens) (c : Col) : ℝ := (A.width c : ℝ)

/-- Admissible positive width test, in compact range. -/
structure Box (F : Face) (K : Kit) (R : ℝ) (A : Tokens) : Prop where
  valid : A ⊆ K.tokens
  fits : A.Fits F
  supp : F.supports A.width
  nonneg : ∀ c, 0 ≤ A.width c
  bound : ∀ c, A.widthR c ≤ R

/-- Admissible and marked in each slot. Does not require a *regular* marker. -/
structure TestWord (F : Face) (K : Kit) (R : ℝ) (A : Tokens) (m : Marker) : Prop
    extends Box F K R A where
  marked : K.Marked A m
  slots : m.slots = F.slots

def Margin (F : Face) (δ : ℝ) (A : Tokens) : Prop :=
  ∀ s ∈ F.slots, ∃ k, (s,k) ∈ F ∧ δ ≤ A.widthR (s,k)

/-- Ordinary: no dust. -/
def Tokens.Plain (A : Tokens) : Prop :=
  ∀ t ∈ A, ∀ F, t.kind ≠ .dust F

/-- Principal part with all marks retained. -/
structure Principal (A X : Tokens) : Prop where
  subset : X ⊆ A
  plain : X.Plain
  width : X.width = A.width
  marks : ∀ t ∈ A, ∀ k l, t.kind = .mark k l → t ∈ X

def Kit.HasPrincipal (K : Kit) : Prop :=
  ∀ A : Tokens, A ⊆ K.tokens → 0 ≤ A.width → ∃ X, Principal A X

/-- A bank of markers with common address, slots, colors and kind.
The `idx` of the template is ignored. -/
structure Bank where
  n : ℕ
  template : Marker

namespace Bank

variable (b : Bank)

def mark (j : Fin b.n) : Marker := {b.template with idx := j}

def word (j : Fin b.n) : Tokens := (b.mark j).word

def union : Tokens := Finset.univ.biUnion b.word

/-- The bank word will occur inside a faster marked word C. -/
def Fits (b : Bank) (K : Kit) (C : Tokens) (m : Marker) : Prop :=
  b.template.slots = m.slots ∧ b.union ⊆ C ∧ K.Before b.union m.word

/-- Number of copies used when comparing this bank with a faster marker m. -/
def copies (s : Scale) (m : Marker) (j : Fin b.n) : ℕ :=
  ⌊s.unit m / (b.n * s.unit (b.mark j))⌋₊

abbrev Copies (s : Scale) (m : Marker) : Type :=
  (j : Fin b.n) × Fin (b.copies s m j)

/-- Mesh rounding error bound. -/
def ratio (s : Scale) (m : Marker) : ℝ :=
  (∑ j, s.unit (b.mark j)) / s.unit m

end Bank

def Marker.bank (m : Marker) : Bank :=
  ⟨m.addr.n, m.reserve 0⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply

/-!
# Insertion estimates

The two types used in the positive law:
`Single` for multiplication into a faster context and
`Row` for an averaging map moving to a faster context.
Both allow trim of the incoming multiplier wire, presented by an
arrow with very small cokernel cost. The trim may use a rank-one
spectator; i.e. trim of the product with this spectator. A rank-one
carrier is used for the rotor.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open scoped Ac

/-- Cost criterion on a passive category. Semantics: cost of an arrow
is the length of its image, viewing through one lens. The rank of the
objects is the length, in particular independent of lens.

No axioms imposed here; needed in the proofs.
-/
structure Cost (N : Ac.{0}) where
  rank : N → ℝ
  cost {X Y : N} : Mor X Y → ℝ

variable {N : Ac.{0}} {X Y Z P D E : N}

def Cost.loss (c : Cost N) (f : Mor X Y) : ℝ := c.rank X - c.cost f

def Cost.deficit (c : Cost N) (f : Mor X Y) : ℝ := c.rank Y - c.cost f

variable [Tensor N]

namespace Insert

/-- Insert with a carrier. -/
def one (f : Mor (X ⊗ₒ Y) Z) (g : Mor D (Y ⊗ₒ E)) :
    Mor (X ⊗ₒ D) (Z ⊗ₒ E) :=
  X ◁ₐ g ≫ₐ (tAssoc _ _ _).inv ≫ₐ f ▷ₐ _

/-- Multiplier through a trim. -/
def through (p : Mor P (Y ⊗ₒ E)) (g : Mor D (P ⊗ₒ D)) :
    Mor D (Y ⊗ₒ E ⊗ₒ D) :=
  g ≫ₐ p ▷ₐ _ ≫ₐ (tAssoc _ _ _).hom

/-- In unrestricted case (no tolerance) use a split epi.
In restricted case allow any almost full trim. -/
def OK (c : Cost N) (tol : Option ℝ) (p : Mor X Y) : Prop :=
  (∃ q, q ≫ₐ p = aid Y) ∨ ∃ t, tol = some t ∧ c.deficit p ≤ t

/-- Single insertion, with tolerance if given and kernel loss bound e.
Must hold with any allowed trim and then any rotor. -/
def Single (c : Cost N) (f : Mor (X ⊗ₒ Y) Z) (tol : Option ℝ) (e : ℝ) : Prop :=
  ∀ {E P : N} (p : Mor P (Y ⊗ₒ E)), c.rank E = 1 → OK c tol p →
    ∀ v : Spigot P, v.Rotor c.rank →
      c.loss (one f (through p v.val)) ≤ e

variable {ι : Type} [Fintype ι]

/-- Row with shared carriers. -/
def row {X Y : ι → N} (f : ∀ i, Mor (X i ⊗ₒ Y i) Z)
    (g : ∀ i, Mor D (Y i ⊗ₒ E)) :
    Mor (bipro fun i => X i ⊗ₒ D) (Z ⊗ₒ E) :=
  bipro.desc fun i => one (f i) (g i)

def leg {P : ι → N} (v : Spigot (bipro P)) (i : ι) :=
  v.val ≫ₐ (bipro.proj P i) ▷ₐ _

/-- Row insertion. Repeat each input with given multiplicity; the trim
is before the repetition, the rotor after. -/
def Row (c : Cost N) {X Y : ι → N} (f : ∀ i, Mor (X i ⊗ₒ Y i) Z)
    (k : ι → ℕ) (tol : Option ℝ) (e : ℝ) : Prop :=
  ∀ {E : N} {P : ι → N} (p : ∀ i, Mor (P i) (Y i ⊗ₒ E)), c.rank E = 1 →
    (∀ i, OK c tol (p i)) →
    ∀ v : Spigot (bipro fun j : (i : ι) × Fin (k i) => P j.1), v.Rotor c.rank →
      c.loss (row (fun j : (i : ι) × Fin (k i) => f j.1)
        (fun j => through (p j.1) (leg v j))) ≤ e

end Insert
end OAI.NumberTheory.Langlands.LatticeModifications.Supply

/-!
# Positive law

Core interface for the vacuum/transport estimates. Works over any
passive tensor category with costs of arrows (representing image
lengths). It is a purely positive assertion: any inserting rotor
in the indicated circumstances yields the given bounds on the resulting
wire arrow. A restricted insertion may use a trim, through which
the rotor must be inserted. Include the ordinary rank formula.

Related combinatorial certificates: heading, principals, bank markers.
For transfer of cube tests to signed words, it suffices to use positive
insertion to pass from a principal; no further compatibility of the
splittings is needed.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

section point

variable {N : Ac.{0}} [Tensor N]

/-- One-stage tests with range R, error ε, margin δ, trim tolerance η,
and minimum bank size r. The tests include all words in the indicated
boxes; e.g., **no gate required**. -/
structure Checks (K : Kit) (F : Face) (s : Scale)
    (b : Book N Token) (c : Cost N) (vol : (Col → ℝ) → ℝ)
    (R ε δ η : ℝ) (r : ℕ) : Prop where
  rank {A m} : TestWord F K R A m →
    |c.rank (b.v A) / s.unit m - vol A.widthR| ≤ ε
  insert {A B m} : TestWord F K R A m → Box F K R B → Disjoint A B → K.Before B m.word →
    Insert.Single c (b.mul A B (A ∪ B)) none (ε * s.unit m)
  trim {A B m m'} : TestWord F K R A m → TestWord F K R B m' →
    Disjoint A B → K.Before B m.word → Margin F δ B →
    Insert.Single c (b.mul A B (A ∪ B)) (some (η * s.unit m')) (ε * s.unit m)
  bank {A C m} : Box F K R A → TestWord F K R C m →
    C.Plain → Disjoint A C → F.Nonempty →
    ∀ j : Bank, j.Fits K C m → K.Before A j.union → r ≤ j.n →
      ∀ tol, (tol = none ∨ (tol = some (η * s.unit m) ∧ Margin F δ C)) →
        Insert.Row c (fun i => b.mul (A ∪ j.word i) (C \ j.word i) (A ∪ C))
          (j.copies s m) tol (ε * s.unit m)
  ratio {C m} : TestWord F K R C m → F.Nonempty →
    ∀ j : Bank, j.Fits K C m → j.ratio s m ≤ ε

end point

open Filter

variable {I : Type} {N : I → Ac.{0}} [∀ i, Tensor (N i)]

/-- Positive law on a face over a flat limit. -/
structure Positive (U : UFrame I) (K : I → Kit) (F : Face) (s : I → Scale)
    (b : ∀ i, Book (N i) Token) (c : ∀ i, Cost (N i)) (vol : (Col → ℝ) → ℝ) : Prop where
  continuous : Continuous vol
  checks : ∀ R ε δ, 0 < ε → 0 < δ →
    ∃ η, 0 < η ∧ ∃ r, ∀ᶠ i in U.f, Checks (K i) F (s i) (b i) (c i) vol R ε δ η r

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
