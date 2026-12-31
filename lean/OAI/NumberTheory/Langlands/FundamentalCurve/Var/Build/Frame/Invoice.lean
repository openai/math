module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame.Debits
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Receipt


/-!
# Invoice bound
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
variable {α β : Type} [Fintype α] [Fintype β]

namespace Frame
variable (F : Frame T α β)

variable [Ready t] {i : Tick}

open Finset

/-- The invoice: peel paid slots in a favorable order. -/
def Invoice (b : F.Leaf i → Band) (c : ℝ) :=
  ∃ (k : ℕ) (e : Fin k ↪ F.Leaf i) (a : F.Leaf i → ℝ),
    (∀ j ∉ Set.range e, b j = full (F.plan i) j) ∧
    (∀ j ∈ Set.range e, j ∉ F.anchors i ∧ Due (F.actual i j) (b j) (a j)) ∧
    total e T (F.sheet i) a ≤ c

variable {F} {x : Ctx R.Bundle} {c : ℝ}

lemma Covered.invoice {p : F.Leaf i → Tile (T.d i) x} (h : F.Covered i)
    (hx : x.Neutral) (sp : Separate p) (w : ∀ j, (p j).w = F.actual i j)
    {b : F.Leaf i → Band} (pay : F.Invoice b c) :
    rk (t.sec univ (seats p) (F.waves i) ⊓ loss p univ b) ≤ extra p univ * c := by
  obtain ⟨k,e,a,off,on_,l⟩ := pay
  have n j := (on_ (e j) ⟨_,rfl⟩).1
  have d j : Due (p (e j)).w (b (e j)) (a (e j)) := by
    rw [w]; exact (on_ _ ⟨_,rfl⟩).2
  have hs r : F.anchors i ⊆ stage e r := by
    intro j hj; rw [mem_stage]
    rintro k rfl; exact (n k hj).elim
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (extra_nonneg ..))
  refine peeling sp e (fun j ↦ (d j).nn)
    (fun j ↦ (d j).pay T (p (e j)).pos)
    (h.base hx sp w (hs 0) fun j hj ↦ off j ((mem_stage_zero e).mp hj)) ?_
  intro j
  rw [(F.atlas i).subtotal e (F.sym ..) (fun _ _ ↦ F.pureP ..)]
  exact h.single hx sp w (hs _) ((here_stage ..).mpr (Nat.lt_succ_self _)) (n j) (d j)

variable [Serre.Available.{0}]
    {X Y : World R clock} {b : Board T.d (α ⊕ β) X}

lemma loss_bound (g : b.Good F.plan) (h : ∀ᶠ i in later, F.Covered i)
    {f : Mor X Y} {u : Tick → α ⊕ β → Tickets} (r : b.Receipt f u)
    (pay : ∀ᶠ i in later, F.Invoice (Build.bare (F.plan i) (u i)) c) :
    rk (b.eval (Rule.graph F.P) ⊓ f.ker) ≤ F.bonus * c := by
  refine le_of_tendsto_of_tendsto (Track.rank (r.inf _)) (F.bonus_lim.mul_const _) ?_
  filter_upwards [h,pay] with i hi p
  refine ((len _).sb_push_le ..).trans ?_
  have d := g.fit i
  rw [Board.raw, d.graph, d.tickets, bonusAt, ← d.extra]
  exact hi.invoice (b.paper.tick i).clear d.separate (fun _ ↦ d.width ..) p

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
