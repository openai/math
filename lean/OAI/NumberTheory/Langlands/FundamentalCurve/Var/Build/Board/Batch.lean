module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Board
public import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-!
# Batching single-row boards and repeating multi-row boards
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

@[instance_reducible]
def batch (s : Shape) {X : s.pos → World R U} (p : ∀ i, Board d Unit (X i)) :
    Board d s.pos (s.eval X) :=
  Shape.rec (motive := fun s ↦ (X : s.pos → _) → (∀ i, Board d Unit (X i)) →
      Board d s.pos (s.eval X))
    (fun _ _ ↦ unit)
    (fun _ p ↦ p ())
    (fun _ _ f g _ p ↦
      (f _ (fun i ↦ p (.inl i))).pair (g _ (fun i ↦ p (.inr i))))
    s X p

section
variable {α : Type*} {L : α → World R U} (p : ∀ i, Board d Unit (L i))

abbrev fold (x : Ctx α) : Board d x.pos (x.eval L) :=
  batch _ (fun i ↦ p (x.lab i))

lemma coh {x y : Ctx α} (e : x.Iso y) :
    (fold p x).Move (fold p y) (e.coh L) e.equiv := by
  induction e using Iso.induction with
  | refl => rw [Iso.coh_refl]; exact Move.refl _
  | trans _ _ h g => rw [Iso.coh_trans]; exact h.trans g
  | symm _ h => rw [Iso.coh_symm]; exact h.symm
  | pair _ _ h g => rw [Iso.coh_pair]; exact h.pair g
  | assoc x y z => rw [Iso.coh_assoc]; exact Move.assoc (fold p x) (fold p y) (fold p z)
  | braid x y => rw [Iso.coh_braid]; exact Move.braid (fold p x) (fold p y)
  | lunit x => rw [Iso.coh_lunit]; exact Move.lunit (fold p x)
  | runit x => rw [Iso.coh_runit]; exact Move.runit (fold p x)

end


def splitKey : (ι ⊕ κ) × ν → (ι × ν) ⊕ (κ × ν)
  | (.inl i, j) => .inl (i,j)
  | (.inr i, j) => .inr (i,j)

@[instance_reducible]
def copies (p : Board d ι X) (s : Shape) : Board d (s.pos × ι) (s.pow X) :=
  Shape.rec (motive := fun s ↦ Board d (s.pos × ι) (s.pow X))
    (unit.select Prod.fst) (p.select Prod.snd)
    (fun _ _ a b ↦ (a.pair b).select splitKey) s

lemma copies_coh {α : Type*} (p : Board d ι X) {x y : Ctx α} (e : x.Iso y) :
    (p.copies x.shape).Move (p.copies y.shape) (e.coh (fun _ ↦ X))
      (e.equiv.prodCongr (.refl _)) := by
  induction e using Iso.induction with
  | refl => rw [Iso.coh_refl]; exact Move.refl _
  | trans _ _ h g => rw [Iso.coh_trans]; exact h.trans g
  | symm _ h => rw [Iso.coh_symm]; exact h.symm
  | pair _ _ h g =>
    rw [Iso.coh_pair]
    exact (h.pair g).select splitKey splitKey _ (by rintro ⟨_|_,_⟩ <;> rfl)
  | assoc x y z =>
    rw [Iso.coh_assoc]
    refine ⟨_, Print.Route.assoc (p.copies x.shape).paper (p.copies y.shape).paper
      (p.copies z.shape).paper, ?_⟩
    rintro _ ⟨(_|_)|_,_⟩ <;> rfl
  | braid x y =>
    rw [Iso.coh_braid]
    exact (Move.braid (p.copies x.shape) (p.copies y.shape)).select splitKey splitKey _
      (by rintro ⟨_|_,_⟩ <;> rfl)
  | lunit x =>
    rw [Iso.coh_lunit]
    refine ⟨_, Print.Route.lunit (p.copies x.shape).paper, ?_⟩
    rintro _ ⟨a|_,_⟩
    · exact Empty.elim a
    · rfl
  | runit x =>
    rw [Iso.coh_runit]
    refine ⟨_, Print.Route.runit (p.copies x.shape).paper, ?_⟩
    rintro _ ⟨_|a,_⟩
    · rfl
    · exact Empty.elim a

/-- Index equivalence following `tInterchange`. -/
def through : (ι ⊕ κ) ⊕ (ν ⊕ τ) ≃ (ι ⊕ ν) ⊕ (κ ⊕ τ) :=
  (Equiv.sumAssoc ..).trans <|
  (Equiv.sumCongr (.refl _) <|
    (Equiv.sumAssoc ..).symm.trans <|
    (Equiv.sumCongr (Equiv.sumComm ..) (.refl _)).trans
      (Equiv.sumAssoc ..)).trans (Equiv.sumAssoc ..).symm

lemma Move.through (p : Board d ι W) (q : Board d κ X)
    (r : Board d ν Y) (s : Board d τ Z) :
    ((p.pair q).pair (r.pair s)).Move ((p.pair r).pair (q.pair s))
      (tInterchange ..) Board.through :=
  (Move.assoc ..).trans <|
    ((Move.refl _).pair <|
      (Move.assoc ..).symm.trans <|
      ((Move.braid ..).pair (.refl _)).trans (Move.assoc ..)).trans (Move.assoc ..).symm

end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
