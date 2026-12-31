module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Spread
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Board.Batch


/-!
# Board correctness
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

namespace Board
open Filter Topology
variable [Fintype ι] [Fintype κ]

/-- All ticks fit plans, and printed kernel is exactly full bill. -/
structure Good (p : Board d ι X) (a : I → ι → Layout) : Prop where
  fit (i : I) : Fits (p.row i) (a i)
  ker (i : I) : (p.paper.tick i).pay.ker = bill (p.row i) (fun j ↦ (a i j).all)

namespace Good
variable {p : Board d ι X} {q : Board d κ Y}

lemma pair {a : I → ι ⊕ κ → Layout}
    (h : p.Good (fun i j ↦ a i (.inl j))) (g : q.Good (fun i j ↦ a i (.inr j))) :
    (p.pair q).Good a where
  fit i := (h.fit i).pair (g.fit i)
  ker i := by
    change (_ ⊗ₐ _).ker = bill (pairSlats (p.row i) (q.row i)) _
    rw [ker_pair, bill_pair, h.ker, g.ker]; rfl

lemma unit {a : I → Empty → Layout} : (Board.unit (U := U) (d := d)).Good a where
  fit i :=
    { count := fun j ↦ j.elim, width := fun j ↦ j.elim, sep := fun {j} ↦ j.elim
      space := by rw [Fintype.prod_empty]; exact mass_one }
  ker i := by
    change (aid _).ker = _
    rw [Mor.ker_aid]
    exact (le_bot_iff.mp (bill_le.mpr fun j ↦ j.elim)).symm

variable {a : I → ι → Layout}

lemma length (h : p.Good a) :
    Tendsto (fun i ↦ ∏ j, (a i j).out (d i) (a i j).all) U.f (𝓝 (len _ X)) := by
  refine (tendsto_len X).congr (fun i ↦ ?_)
  rw [← codim_epic (p.paper.tick i).ep, h.ker, (h.fit i).codim_bill]

lemma select (h : p.Good a) (e : κ ≃ ι) :
    (p.select e).Good (fun i j ↦ a i (e j)) where
  fit i := (h.fit i).reindex e
  ker i := (h.ker i).trans (bill_reindex _ e _).symm

lemma select' (h : p.Good a) (e : κ ≃ ι) {b}
    (r : ∀ i j, a i (e j) = b i j) : (p.select e).Good b :=
  (show (fun i j ↦ a i (e j)) = b from funext fun i ↦ funext (r i)) ▸ h.select e

lemma batch (s : Shape) {X : s.pos → World R U} (p : ∀ i, Board d Unit (X i))
    {a : I → s.pos → Layout} (h : ∀ j, (p j).Good (fun i _ ↦ a i j)) :
    (Board.batch s p).Good a := by
  induction s with
  | one => exact unit
  | leaf => exact h ()
  | pair _ _ g k =>
    exact pair (g _ (fun j ↦ h (.inl j))) (k _ (fun j ↦ h (.inr j)))

lemma copies (h : p.Good a) (s : Shape) :
    (p.copies s).Good (fun i j ↦ a i j.2) := by
  induction s with
  | one =>
    let e : Empty × ι ≃ Empty :=
      ⟨Prod.fst, Empty.elim, fun j ↦ j.1.elim, fun j ↦ j.elim⟩
    exact (unit (a := fun _ ↦ Empty.elim)).select' e (fun _ j ↦ j.1.elim)
  | leaf => exact h.select (Equiv.punitProd ι)
  | pair s t g k =>
    let b : I → (s.pos × ι) ⊕ (t.pos × ι) → Layout := fun i j ↦
      a i (Sum.elim Prod.snd Prod.snd j)
    let e : (s.pos ⊕ t.pos) × ι ≃ (s.pos × ι) ⊕ (t.pos × ι) :=
      ⟨splitKey, (Equiv.sumProdDistrib ..).symm, by rintro ⟨_|_,_⟩ <;> rfl,
        by rintro (_|_) <;> rfl⟩
    exact (pair (a := b) g k).select' e (by rintro _ ⟨_|_,_⟩ <;> rfl)

end Good
end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
