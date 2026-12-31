module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Pulse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.IssueCheck


/-!
# Price request and fresh cell board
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

structure Bid (T : System t) (A : Shape) where
  pulse : Pulse T A
  live : pulse.live = true
  k : ℝ
  v : ℝ
  low : k ≤ v
  pos : 0 < v

variable {A : Shape}

namespace Bid
variable (b : Bid T A)

@[instance_reducible]
def chip := mintActive (b.pulse.grows b.live) b.low b.pos
abbrev w := b.chip.w

lemma grows : Tendsto b.w later atTop := mint_grows (b.pulse.grows b.live) _

lemma yield : YieldFull T b.chip.layout b.v := by
  simpa [chip,mintActive] using b.chip.full_single rfl rfl b.grows

abbrev cell (i) := (T.d i).cell (b.w i)
abbrev slat (i) := cellSlat (T.d i) (b.chip.pos i)
abbrev kraw (i) := (T.d i).ker (b.w i) b.chip.full

lemma neat (i) : (b.cell i).Neutral := (T.deal i).neutral (b.chip.pos i)

lemma bill_eq (i) (r : Tickets) :
    bill (fun _ : Unit ↦ b.slat i) (fun _ ↦ r) = (T.d i).ker (b.w i) (r 0) := by
  simp [bill, slat, cellSlat, Tile.kern, Tile.root]
  exact Ctx.Emb.insertA_refl ..

lemma fit (i) :
    Fits (fun _ : Unit ↦ b.slat i) (fun _ ↦ b.chip.layout i) :=
  (Blank.single (T.deal i).toClear (b.chip.pos i)).fits _

variable [Serre.Available.{0}]

structure Win where
  cash : World R clock
  pay (i : Tick) : Mor (b.cell i).space.gen (gen cash i)
  epi i : (pay i).Epic
  int i : (b.cell i).space.Integral (R.ofN (cash.rep i)) (pay i)
  ker i : (pay i).ker = b.kraw i

lemma win : Nonempty b.Win := by
  choose S h using fun i ↦
    (R.exists_sub_nGen_iff (b.neat i).space.inN (b.kraw i)).mpr
      ((T.deal i).clear (b.chip.pos i) _)
  let f i := R.nGen.map (S i).proj
  have epi i : (f i).Epic := R.exact_nGen.map_epic (S i).proj_epic
  have ker i : (f i).ker = b.kraw i :=
    (R.exact_nGen.sub_eq_ker_proj _).symm.trans (h i)
  refine ⟨⟨(plan R clock).obj _ ?_, f, epi, fun i ↦ ⟨(S i).proj,rfl⟩, ker⟩⟩
  refine ⟨b.v + 1, ?_⟩
  filter_upwards [b.yield.eventually (ge_mem_nhds (lt_add_one _))] with i l
  apply le_trans _ l
  change len R.G (R.nGen (S i).quot) ≤ _
  rw [← codim_epic (epi i),ker]
  simpa [b.bill_eq] using! ((b.fit i).codim_bill (fun _ ↦ (b.chip.layout i).all)).le

namespace Win
variable [Ready t] {b} (w : b.Win)

@[instance_reducible]
def board : Board T.d Unit w.cash :=
  ⟨⟨fun i ↦ ⟨_,b.neat i,w.pay i,w.epi i,w.int i⟩⟩,fun i _ ↦ b.slat i⟩

@[instance_reducible]
def slot : Stock T b.chip.layout :=
  ⟨w.cash, w.board, b.fit,
    fun i ↦ (w.ker i).trans (b.bill_eq i (b.chip.layout i).all).symm⟩

@[instance_reducible]
def stamp : Stamp T :=
  ⟨A,⟨b.chip,w.slot⟩,zero_lt_one,
    fun e ↦ Bool.noConfusion e,fun _ ↦ ⟨rfl,b.grows,_,rfl⟩⟩

@[instance_reducible]
def pin : Plug (palette T) A := ⟨w.stamp,.refl _⟩

lemma length : len _ w.pin.cash = b.v := w.slot.length b.yield

end Win
end Bid
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
