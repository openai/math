module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Scene


/-!
# Attaching boards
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

variable {W X Y Z : World R clock}

@[instance_reducible]
def flat (q : Board T.d ι X) : Board T.d (m.A.pos ⊕ m.pins.pos ⊕ ι) (m.amb ⊗ₒ X) :=
  ((deck m).pair q).select (Equiv.sumAssoc ..).symm

lemma flat_eval (q : Board T.d ι X) (r) :
    (flat m q).eval r = ((deck m).pair q).eval (r.relabel (Equiv.sumAssoc ..).symm) :=
  Board.eval_select ..

lemma flat_link (c : Loom (palette T) m.A) :
    (scene T).link m c = (flat m (spool c)).eval (play (m.take c)) :=
  ((take_move m c).symm.eval (play (m.take c))).trans (flat_eval ..).symm

variable [Fintype ι]

open Sum

lemma flat_fit {a : Tick → _ → Layout} {q : Board T.d ι X}
    (g : (deck m).Good
      (fun i ↦ a i ∘ Sum.map id inl))
    (h : q.Good (fun i ↦ a i ∘ inr ∘ inr)) :
    (flat m q).Good a := by
  let b i := a i ∘ Equiv.sumAssoc ..
  have p : ((deck m).pair q).Good b := by
    apply Board.Good.pair _ h
    convert g using 1
    funext i j; cases j <;> rfl
  exact p.select' _ (fun i j ↦ congrArg (a i) (Equiv.apply_symm_apply _ j))

lemma flat_good (c : Loom (palette T) m.A) :
    (flat m (spool c)).Good (base (m.take c)).plan :=
  flat_fit m (Board.Good.pair roots_good (spool_good _)) (spool_good _)

lemma Board.Receipt.select [Fintype κ] {q : Board T.d ι X} {f : Mor X Y}
    (e : κ ≃ ι) {a : Tick → κ → Tickets}
    (h : q.Receipt f (fun i ↦ a i ∘ e.symm)) :
    (q.select e).Receipt f a := by
  have b i : bill (q.row i) (a i ∘ e.symm) = bill ((q.select e).row i) (a i) := by
    rw [← bill_reindex _ e, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    rfl
  exact ⟨h.ep, Track.congr_all h.shows (fun i ↦ congrArg _ (b i)),
    h.cover.mono fun i l ↦ l.trans (b i).le⟩

lemma flat_receipt {a : Tick → _ → Tickets} {q : Board T.d ι X}
    {f : Mor m.amb Y} {g : Mor X Z}
    (p : (deck m).Receipt f (fun i ↦ a i ∘ Sum.map id inl))
    (r : q.Receipt g (fun i ↦ a i ∘ inr ∘ inr)) :
    (flat m q).Receipt (f ⊗ₐ g) a := by
  refine Board.Receipt.select _ (Board.Receipt.pair ?_ r)
  convert p using 1
  funext i j; cases j <;> rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
