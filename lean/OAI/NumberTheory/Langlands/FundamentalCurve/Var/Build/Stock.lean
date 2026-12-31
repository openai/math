module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Issue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Yield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Pad


/-!
# Currency stock
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]

structure Stock (T : System t) (a : Tick → Layout) where
  pay : World R clock
  board : Board T.d Unit pay
  good : board.Good (fun i _ ↦ a i)

namespace Stock

variable {a : Tick → Layout} {v : ℝ} (s : Stock T a)

lemma length_check {Y} {f : Mor s.pay Y} {b : Tick → Tickets}
    (r : s.board.Receipt f (fun i _ ↦ b i)) (h : Yield T a b v) :
    len _ Y = v :=
  tendsto_nhds_unique (r.length s.good) (by simpa [Yield] using h)

lemma length (h : YieldFull T a v) : len _ s.pay = v :=
  s.length_check s.good.receipt h

def Fresh : Prop := ∀ i, (a i).count = 1 → Single (a i).w (s.board.row i ())

lemma create (ha : ∀ i, 0 < (a i).count) (hw : ∀ i, 0 < (a i).w)
    (hb : ∀ i, (a i).bonus = 1) (h : YieldFull T a v) :
    ∃ s : Stock T a, s.Fresh := by
  obtain ⟨X,p,g,q⟩ := issue (fun i ↦ (T.deal i).toClear) a ha hw hb
    (U := clock) ⟨v+1, h (ge_mem_nhds (by linarith : v < v+1))⟩
  exact ⟨⟨X,p,g⟩,q⟩

end Stock

/-- Currency pin. -/
structure Socket (T : System t) (α : Type) [Fintype α] where
  chip : Chip T α
  slot : Stock T chip.layout

variable {α β : Type} [Fintype α] [Fintype β]

lemma Chip.create {c : Chip T α} (b : ∀ i, c.amp i = 1)
    {v} (h : YieldFull T c.layout v) :
    ∃ s : Stock T c.layout, s.Fresh :=
  Stock.create (fun i ↦ spread_pos c.many i) c.pos b h

@[instance_reducible]
def Chip.pad (c : Chip T α) (Y : World R clock) : Chip T α :=
  { c with
    amp := fun i ↦ c.amp i * len _ (gen Y i)
    bonus := c.bonus * len _ Y
    limit := c.limit.mul (tendsto_len Y)
  }

namespace Socket

variable (s : Socket T α)

abbrev pay := s.slot.pay

abbrev board := s.slot.board

@[instance_reducible]
def place (f : α ↪ β) : Socket T β := ⟨s.chip.place f, s.slot⟩

@[instance_reducible]
def pad (Y : World R clock) : Socket T α :=
  ⟨_, show Stock T (s.chip.pad Y).layout from ⟨_, _, s.slot.good.pad Y⟩⟩

end Socket
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
