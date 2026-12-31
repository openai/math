module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Visit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Engine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.ForwardAPI
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.UltraCAT0

/-!
# Physical chart realization

An actual graph engine in the frame at a visit, by the raw dictionary
realization. Focus is the certificate that readings of a marker on these
charts can use a fixed physical script.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

/-- One level-zero source axis followed by level-two receiver axes. -/
def wireLevel (n : ℕ) (i : Fin n) : ℕ := if i.val = 0 then 0 else 2

variable {f : Farm P U} {y : f.State} {n : ℕ}

structure Cast (v : Visit y) (n : ℕ) (M : Type) [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] where
  rank : ℕ
  book : v.cal.Dictionary M rank
  exhibit : book.Realization (wireLevel n)
  valid : v.cal.Valid

namespace Cast

variable {v : Visit y} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable (c : Cast v n M)

/-- Expose as engine. -/
def engine : Engine n M where
  X := v.cal.Space (wireLevel n)
  complete := c.valid.complete _
  p := 0
  bath := c.exhibit.bath
  graph := c.exhibit.graph
  dual := c.exhibit.dual

/-- A marker that reads directly at an attested address (both orientations). -/
def Focus (a : v.Addr) (m : M) : Prop :=
  ∀ b, c.book.Hit b (v.row b a) m

end Cast
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
