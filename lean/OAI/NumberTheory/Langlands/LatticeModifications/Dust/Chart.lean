module

public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
public import OAI.NumberTheory.Langlands.TFun.TIso

/-!
# Charts for binary dust

Arithmetic coefficient model for Papers 4/5.

From an **ambient** book on neutral wires:
* Choose an ordinary quotient of each page. Emitting multipliers
  through these quotients gives the ordinary mill used in dust equations.
* For each cell, choose a summand-in-the-quotient column. We represent it
  by another chart in the *ambient* column: a pair of arrows up/down,
  split when we put the ordinary projectors between them.

All formulas completely local; laws as usual qualified by the inventory.
Everything but ambient data is in a receiving tensor category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {K N : Ac.{0}} [Tensor K] [Tensor N]

namespace Dust

/-- A page presented against an ambient object. -/
structure Slice {C : Ac} (X : C) where
  v : C
  down : Mor X v
  up : Mor v X

namespace Slice

variable {C D : Ac} {X Y : C} (s : Slice X)

def Split : Prop := s.up ≫ₐ s.down = aid _
def proj : Mor X X := s.down ≫ₐ s.up

def full (X : C) : Slice X := ⟨X, aid _, aid _⟩

def move (e : IsoA X Y) : Slice Y :=
  ⟨_, e.inv ≫ₐ s.down, s.up ≫ₐ e.hom⟩

def map (F : AF C D) : Slice (F X) :=
  ⟨_, F.map s.down, F.map s.up⟩

def bipros {ι : Type} [Finite ι] {X : ι → C} (t : ∀ i, Slice (X i)) : Slice (bipro X) :=
  ⟨_, bipro.map fun i => (t i).down, bipro.map fun i => (t i).up⟩

def wr [Tensor C] (Z : C) : Slice (X ⊗ₒ Z) :=
  ⟨_, s.down ▷ₐ Z, s.up ▷ₐ Z⟩

end Slice

/-- The chart data. -/
structure Chart (m : Mill K Badge) (G : TFun K N) where
  base (A : Badges) : Slice (G (m.b.v A))
  signed (c : Cell Badge) : Slice (G (m.cell c).col)

namespace Chart

variable {m : Mill K Badge} {G : TFun K N}
variable (g : Chart m G)

abbrev π (A) := (g.base A).down

/-- Ordinary book, multiplying in the quotient. -/
def book : Book N Badge where
  v A := (g.base A).v
  unit := (m.b.map G).unit ≫ₐ g.π _
  mul A B C :=
    (g.base A).up ⊗ₐ (g.base B).up ≫ₐ (m.b.map G).mul A B C ≫ₐ g.π C

def db (A) : Mor (G (bip (m.b.v A) (m.b.v A)))
    (bip (g.book.v A) (g.book.v A)) :=
  (G.bipIso ..).hom ≫ₐ bip.map (g.π A) (g.π A)

/-- Multipliers issued from the ambient mill. -/
def mill : Mill N Badge where
  b := g.book
  r := {
    book := m.r.book.map G
    turn := fun H j => G.map (m.r.turn H j) ≫ₐ (G.mul ..).inv ≫ₐ g.db j ▷ₐ G (m.car H)
  }

def term (A H) : Slice (G (m.term A H)) :=
  ((g.base A).wr (G (m.car H))).move (G.mul ..)

abbrev termπ (A H) : Mor (G (m.term A H)) (g.mill.term A H) :=
  (g.term A H).down

def terms {ι : Type} [Finite ι] (H) (A : ι → Badges) :
    Slice (G (bipro fun i => m.term (A i) H)) :=
  (Slice.bipros fun i => g.term (A i) H).move (G.biproIso _).symm

abbrev termsπ {ι : Type} [Finite ι] (H) (A : ι → Badges) :
    Mor (G (bipro fun i => m.term (A i) H)) (bipro fun i => g.mill.term (A i) H) :=
  (g.terms H A).down

abbrev col (c : Cell Badge) : Slice (G (m.cell c).col) :=
  g.terms c.G (fun _ : Bits c.G => c.A)

abbrev row (c : Cell Badge) : Slice (G (m.cell c).row) :=
  g.terms c.G (fun e : Pair c.G => c.A ∪ e.j)

abbrev test (c : Cell Badge) : Mor (G (m.cell c).col) (g.mill.cell c).row :=
  G.map (m.cell c).d ≫ₐ (g.row c).down

/-- Signed sections. -/
def weave : Weave N Badge where
  toMill := g.mill
  v c := (g.signed c).v
  inc c := (g.signed c).up ≫ₐ (g.col c).down
  retract c := (g.col c).up ≫ₐ (g.signed c).down

structure Quotient (B : Badges) : Prop where
  split {A} : A ⊆ B → (g.base A).Split
  empty : (g.π ∅).IsIso
  mul {A D E} : CatWords A D E → E ⊆ B →
    (m.b.map G).mul A D E ≫ₐ g.π E =
      g.π A ⊗ₐ g.π D ≫ₐ g.book.mul A D E

/-- Condition on a signed chart. -/
structure Splits (c : Cell Badge) : Prop where
  split : (g.signed c).up ≫ₐ (g.col c).proj ≫ₐ (g.signed c).down = aid _
  cycle : (g.signed c).up ≫ₐ g.test c = 0

structure Valid (B : Badges) : Prop where
  quotient : g.Quotient B
  separates : g.book.Separates B
  splits {c : Cell Badge} : c.Fits B → g.Splits c
  signed : g.weave.Valid B
  signed_sep : g.weave.Separates B

def Sharp (B : Badges) (p : Supply.Cost N) : Prop :=
  ∀ c : Cell Badge, c.Fits B →
    p.rank (g.signed c).v = p.rank (g.mill.cell c).col - p.cost (g.test c)

/-- Transport along a tensor functor. -/
def map {P : Ac.{0}} [Tensor P] (F : TFun N P) : Chart m (G.seq F) where
  base A := (g.base A).map F.toAF
  signed c := (g.signed c).map F.toAF

/-- Transport along a tensor isomorphism. -/
def drag {G' : TFun K N} (η : G.TIso G') : Chart m G' where
  base A := (g.base A).move (η.app _)
  signed c := (g.signed c).move (η.app _)

end Chart

namespace Mill

variable {α : Type} (m : Mill K α)

/-- All binary spigots are hot. Used on **ambient** mills. -/
def Heated (B : Finset α) : Prop :=
  ∀ H, H ⊆ B.powerset → ∀ j ∈ H, Spigot.Hot ⟨_, m.r.turn H j⟩

/-- Dictionary agreement. -/
structure Agrees [DecidableEq α] (B : Finset α) (m m' : Mill K α) : Prop where
  base : Book.Agrees B m.b m'.b
  carrier : Book.Agrees B.powerset m.r.book m'.r.book
  turn {H} : H ⊆ B.powerset → ∀ j ∈ H, ArrowEq (m.r.turn H j) (m'.r.turn H j)

end Mill

structure Slice.Same {C : Ac} {X Y : C} (s : Slice X) (t : Slice Y) : Prop where
  down : ArrowEq s.down t.down
  up : ArrowEq s.up t.up

/-- Dictionary agreement of charts. -/
structure Chart.Agrees {m m' : Mill K Badge} {G : TFun K N}
    (B : Badges) (g : Chart m G) (g' : Chart m' G) : Prop where
  ambient : Mill.Agrees B m m'
  base {A} : A ⊆ B → Slice.Same (g.base A) (g'.base A)
  signed {c : Cell Badge} : c.Fits B → Slice.Same (g.signed c) (g'.signed c)

end Dust
end OAI.NumberTheory.Langlands.LatticeModifications

