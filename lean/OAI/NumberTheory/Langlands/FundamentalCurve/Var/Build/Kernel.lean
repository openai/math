module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Entry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Portions
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame.Invoice


/-!
# Paying an invoice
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
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

variable (c : Loom (palette T) m.A) (u : c.pos → Portion T.M)

/-- Tickets for pins of c, whole on m. -/
def tickets (i : Tick) : (m.take c).rows → Tickets :=
  Sum.elim (fun _ ↦ (root i).all)
    (Sum.elim (fun j ↦ ((pins m.pins j).layout i).all)
      (fun j ↦ pass (u j) i))

variable (ok : ∀ j, (meter T).InRange (c.lab j).stamp (u j))
include ok

lemma batch_receipt :
    (spool c).Receipt ((meter T).batch c u).map (fun i j ↦ pass (u j) i) :=
  Board.Receipt.batch _ _ _ (fun j ↦ Stamp.receipt (ok j))

lemma link_receipt :
    (flat m (spool c)).Receipt (m.amb ◁ₐ ((meter T).batch c u).map) (tickets m c u) := by
  refine flat_receipt _ ?_ (batch_receipt m c u ok)
  convert (deck_good m).receipt using 1
  funext i j; cases j <;> rfl

variable {b : ℝ} (st : (meter T).static (m.take c))
  (invo : ∀ᶠ n in atTop, (meter T).Invoice m c u b n)
include st invo

lemma invoices :
    ∀ᶠ i in later, (base (m.take c)).Invoice
      (bare ((base (m.take c)).plan i) (tickets m c u i)) b := by
  filter_upwards [n_large.eventually invo, eventually_all.mpr (fun j ↦ Stamp.due (ok j))]
    with i inv due
  obtain ⟨k,e,pay,l⟩ := inv
  refine ⟨k,e,(meter T).amount m c u i.n,?_,?_,?_⟩
  · rintro ⟨j|j|j,a⟩ n
    · rfl
    · rfl
    · exact (n ((pay _).mpr ⟨_,rfl⟩)).elim
  · rintro ⟨j,a⟩ h
    obtain ⟨j,rfl⟩ := (pay _).mp h
    exact ⟨fun g ↦ mem_court.mp g, due j a a.isLt⟩
  · rw [← sheetAt _ st]
    exact l

lemma kernel :
    rk ((scene T).link m c ⊓ (m.amb ◁ₐ ((meter T).batch c u).map).pull ⊥)
      ≤ (meter T).bonuses (m.take c).pins * b := by
  rw [flat_link, play_graph, Mor.pull_bot]
  exact Frame.loss_bound (flat_good m c)
    (Frame.bare_covered (pins_active (m.take c).pins)) (link_receipt m c u ok)
    (invoices m c u ok st invo)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
