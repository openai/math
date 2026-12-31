module

public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sheet
public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive

/-!
# Machines

A machine over years `I` provides books of multipliers with Bench coefficient
structure. Algebra and operations *before* fixing an ultrafilter or admissible
uses. There may be several masks each year: a raw matrix has independent values
for each mask (most applications take mask type `Unit`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

/-- Coefficient yearbook with graded algebras. -/
structure Machine (I : Type) where
  bench : I → Bench
  R : ∀ i, Graded (bench i).N Grade
  Mask : I → Type := fun _ => Unit
  [finite : ∀ i, Finite (Mask i)]

attribute [instance] Machine.finite

section linear
variable {G : Type} [AddCommGroup G]
variable {N C : Ac.{0}} [Tensor N] [QLinear C]
variable {R : Graded N G} {F : AF N C} {A : Active F} {g : G}
variable {X Y : N} {p q : Pkt N G}

instance : Module ℚ (Car R A g X Y) :=
  inferInstanceAs (Module ℚ (Mor _ _))

instance : Module ℚ (Mat R A p q) :=
  inferInstanceAs (Module ℚ (∀ i j, Ent R A (p.term i) (q.term j)))

end linear

variable {I : Type} (M : Machine I)

abbrev Machine.N (i : I) := (M.bench i).N

/-- Raw matrix on batches. -/
def MX (p q : Batch M.N) : Type :=
  ∀ i, M.Mask i → Mat (M.R i) (M.bench i).A (p i) (q i)

/-- Storage region. -/
abbrev Region := (i : I) → (M.bench i).S.Region

namespace MX

variable {M} {p q : Batch M.N}

def val (f : MX M p q) (i : I) (j : M.Mask i) :
    Mat (M.R i) (M.bench i).A (p i) (q i) :=
  f i j

instance : AddCommGroup (MX M p q) :=
  inferInstanceAs (AddCommGroup (∀ i, M.Mask i → Mat (M.R i) (M.bench i).A (p i) (q i)))

instance : Module ℚ (MX M p q) :=
  inferInstanceAs (Module ℚ (∀ i, M.Mask i → Mat (M.R i) (M.bench i).A (p i) (q i)))

def id (M : Machine I) (p) : MX M p p :=
  fun _ _ => Mat.id _ _ _

def seq {r} (f : MX M p q) (g : MX M q r) : MX M p r :=
  fun i j => (f.val i j).seq (g.val i j)

def wl (r : Batch M.N) (f : MX M p q) : MX M (r.mul p) (r.mul q) :=
  fun i j => (f.val i j).wl (r i)

def wr (f : MX M p q) (r : Batch M.N) : MX M (p.mul r) (q.mul r) :=
  fun i j => (f.val i j).wr (r i)

/-- Eventual equality. -/
def Same (U : UFrame I) (f g : MX M p q) : Prop :=
  ∀ᶠ i in U.f, ∀ j, f.val i j = g.val i j

/-- Eventual support in a region. -/
def Uses (U : UFrame I) (r : Region M) (f : MX M p q) : Prop :=
  ∀ᶠ i in U.f, ∀ j k l, (M.bench i).s.Supports (r i) ((f.val i j).at k l).arr

end MX

/-- Station specifies the ultrafilter, available tokens with scale units, and
color face. -/
structure Station (I : Type) where
  U : UFrame I
  K : I → Kit
  s : I → Scale
  F : Face
  /-- Optional padding in ordinary width tests (not used for parcels). -/
  pad : ℚ := 0
  /-- Optional marker batch gate for ordinary tests. -/
  batch : ℕ := 0
  /-- Optional usage trim for ordinary tests. -/
  trim : (I → Tokens) → Prop := fun _ => True
  /-- Allowed chunks for squeezing. -/
  starts : I → Tokens → Prop := fun _ => Tokens.Steps

def Station.Gate (s : Station I) (m : Marker) :=
  s.F.Nonempty → s.batch ≤ m.addr.batch

abbrev Roles (I : Type) := I → Set ℕ

open Filter

/-- Tokens of batches eventually disjoint. -/
def Fresh {N : I → Ac.{0}} (U : UFrame I) (p q : Batch N) : Prop :=
  ∀ᶠ i in U.f, Disjoint (p.use i) (q.use i)

variable (S : Station I) {D : Type}

/-- Weight before markers. -/
def weight (p : Batch M.N) (i : I) : ℝ :=
  ∑ j, (M.bench i).rank ((p i).term j).aux

def rank (U : UFrame I) (p : Batch M.N) : ℝ :=
  limUnder U.f (weight M p)

/-- One open sheet may use any allowed tokens of the kit; each term has
the claimed yearly width. -/
structure Clear {N : I → Ac.{0}} (p : Sheet N D) : Prop where
  approaches : Approaches S.U S.F p.tag.year p.tag.width
  allowed : Allowed S.U S.K S.F p.box.use
  term : ∀ᶠ i in S.U.f, ∀ j,
    let x := (p.box i).term j
    deg (word x) = x.g ∧ (word x).width = p.tag.year i

/-- Sheeted parcel: regular tokens only and restricted roles, with spare
batches left available, and weights eventually bounded. -/
structure Parcel (r : Roles I) (p : Sheet M.N D) : Prop extends Clear S p where
  usage : Usage S.U S.K S.F r p.box.use
  bound : ∃ c, ∀ᶠ i in S.U.f, weight M p.box i ≤ c

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
