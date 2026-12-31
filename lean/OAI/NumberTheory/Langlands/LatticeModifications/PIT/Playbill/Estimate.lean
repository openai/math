module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.CellCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.PencilBound

/-!
# Single-station ward estimate

Samples all seeds fitting a bounded fee box with bounded auxiliary
rank. Simultaneously for all glowing scalar fees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open Lab Probe

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
    (B : Playbill M D ι)

structure Steady {C : DG.DGCat.{0}} [DG.Stable C]
    (V : Price (B.test.Rep C).triCat)
    (X : (B.test.Rep C).Obj) (K : ℝ) : Prop where
  band : V.Ioc (-K) K X
  mass : V.mass X ≤ K
  cost {a : D} {δ : ℝ} : 0 ≤ δ → B.Glows a δ →
    (B.edict.relief a).arrowCost V X ≤ K * δ

variable {σ : Type} [Fintype σ] [FundingAPI]

theorem steady [GlimmerAPI] [Test.PushLaw] [Test.QuotedFundingAPI]
    {n} (P : B.Stocked n)
    {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.studio.heart} (g : Y.Good 1)
    {X : (B.test.Rep Y.metal.C).Obj} {x : B.seeds.Obj} (see : B.studio.Seen Y x X)
    {s : Stencil σ ι} (full : s.Full)
    (dir : ∀ i, B.test.cone.Pos (qr (s.dir i)))
    {u} (hu : u ∈ upper)
    {V} (q : B.test.QuotedAt Y.metal.price (s.route u) V)
    {R : ℚ} {b d} (bank : B.Bank R b)
    {t K} (hd : 0 ≤ d) (budget : Budget n u t (b*d) K)
    (cell : ∀ p, Test.Reads s n u t B.test p → B.Cell x p R d) :
    B.Steady V X K := by
  have col := P.rich.column g.metal.complete full dir hu q
    (mul_nonneg bank.coef hd) budget
  exact ⟨col.band (fun p r => see.band (cell p r).live),
    col.mass (fun p r => (cell p r).price_mass P g see bank),
    fun h v => col.cost h _ (fun p r => (cell p r).price_cost P g see bank v)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
