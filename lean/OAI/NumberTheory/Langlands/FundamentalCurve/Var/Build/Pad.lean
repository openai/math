module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Board.Good


/-!
# Attaching passive catalysts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable [Ready t] {ι κ ν τ : Type}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}
variable {d : I → Deck t}

def Layout.pad (a : Layout) (b : ℝ) : Layout := { a with bonus := a.bonus * b }

namespace Board

@[instance_reducible]
def inert (X : World R U) : Board d Empty X := ⟨.id X, fun _ ↦ Empty.elim⟩

@[instance_reducible]
def pad (p : Board d ι X) (Y : World R U) : Board d ι (X ⊗ₒ Y) :=
  (p.pair (inert Y)).select Sum.inl

lemma pad_eval (p : Board d ι X) (Y : World R U) (r : Rule d ι) :
    (p.pad Y).eval r = (p.eval r).tensor ⊤ :=
  (p.tensor_left (inert Y) r).symm

lemma pair_select (p : Board d ι X) (q : Board d κ Y)
    (f : ν → ι) (g : τ → κ) (a : ν ⊕ τ → ι ⊕ κ)
    (hf : ∀ i, a (.inl i) = .inl (f i)) (hg : ∀ i, a (.inr i) = .inr (g i)) :
    (p.select f).pair (q.select g) = (p.pair q).select a := by
  unfold pair select
  apply congrArg (Board.mk _)
  funext i j
  cases j with
  | inl => rw [hf]; rfl
  | inr => rw [hg]; rfl

lemma pad_right (p : Board d ι X) (q : Board d κ Y) (Z : World R U)
    (r : Rule d (ι ⊕ κ)) :
    (p.pair (q.pad Z)).eval r =
    (tAssoc X Y Z).hom.push (((p.pair q).eval r).tensor ⊤) := by
  rewrite [tensor_left _ (inert Z), (Move.assoc ..).eval, Rule.relabel_relabel, ← eval_select]
  let a : ι ⊕ κ → ι ⊕ (κ ⊕ Empty) := fun i ↦ (Equiv.sumAssoc ..) (.inl i)
  exact congrArg (fun b : Board d _ _ ↦ b.eval r) <|
    pair_select p (q.pair (inert Z)) id Sum.inl a (fun _ ↦ rfl) (fun _ ↦ rfl)

lemma Good.pad {p : Board d Unit X} {a : I → Unit → Layout}
    (h : p.Good a) (Y : World R U) :
    (p.pad Y).Good (fun i j ↦ (a i j).pad (len R.G (gen Y i))) where
  fit i := {
    count := (h.fit i).count
    width := (h.fit i).width
    sep := fun hj hl ne r s he ↦ (h.fit i).sep hj hl ne r s (Sum.inl.inj he)
    space := by
      change mass ((p.paper.src i).pair ((Print.id Y).src i)) = _
      rw [mass_pair, (h.fit i).space]
      change (∏ j, (a i j).cost) * len R.G (gen Y i) = _
      simp [Layout.cost, Layout.pad]; ring
  }
  ker i := by
    change ((p.paper.tick i).pay ⊗ₐ aid (gen Y i)).ker =
      bill (fun j ↦ (p.row i j).map (inl _ ((Print.id Y).src i))) (fun j ↦ (a i j).all)
    rw [ker_pair, Mor.ker_aid, Sb.boxPlus_bot, bill_map, insertA_inl, h.ker]
    rfl

end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
