module

public import OAI.NumberTheory.Langlands.ULPlan.ShapeRaw
public import OAI.NumberTheory.Langlands.ULPlan.ColumnsTensor
public import OAI.NumberTheory.Langlands.Shape.ShapeColumnKernel
public import OAI.NumberTheory.Langlands.Shape.ColumnTensorPull
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ConcreteBasic
public import OAI.NumberTheory.Langlands.Shape.ShapeBoxBasic

/-!
# Raw representatives: columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open CategoryTheory.Langlands

open scoped Ac

open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

variable [∀ i, Tensor (C i)] [P.full.MulClosed] [P.full.UnitClosed] [P.Monoidal]
variable (s : Shape) (X X' : s.pos → P.cat)

variable [∀ i, TensorExact (C i)]
  {J : Type*} [Finite J]

theorem monic_boxOut {i : I} {Y : s.pos → C i}
    (f : ∀ k, Mor ((X k).rep i) (Y k)) (h : ∀ k, (f k).Monic) :
    (P.boxOut s X f).Monic :=
  (P.boxRep s X i).hom_monic.seq (Shape.monic_map h)

theorem range_boxOut {i : I} {Y : s.pos → C i}
    (f : ∀ k, Mor ((X k).rep i) (Y k)) :
    (P.boxOut s X f).range = s.box (fun k => (f k).range) := by
  rw [boxOut, (P.boxRep s X i).hom_epic.range_seq, Shape.range_map]

/-- Lift a column at a slot through the representative framing. -/
def boxColumn (i : I) (k : s.pos) (p : Sb (copies J ((X k).rep i))) :
    Sb (copies J ((s.eval X).rep i)) :=
  (bipro.map (fun _ => (P.boxRep s X i).hom)).pull (s.column (fun k => (X k).rep i) k p)

theorem boxColumn_pull {i : I} {Y : s.pos → C i}
    (f : ∀ k, Mor ((X k).rep i) (Y k)) (h : ∀ k, (f k).Monic)
    (k : s.pos) (p : Sb (copies J (Y k))) :
    P.boxColumn s X i k ((bipro.map (fun _ => f k)).pull p) =
      (bipro.map (fun _ => P.boxOut s X f)).pull (s.column Y k p) := by
  rw [boxColumn, Shape.column_pull f k (fun a _ => h a), ← Mor.seq_pull,
    bipro.map_seq_map, boxOut]

theorem columns_boxColumn (k : s.pos) (p : ∀ i, Sb (copies J ((X k).rep i))) :
    P.columns (s.eval X) (fun i => P.boxColumn s X i k (p i)) =
      s.column X k (P.columns (X k) p) := by
  induction s with
  | one => exact Empty.elim k
  | leaf =>
    change P.columns (X ()) (fun i => (bipro.map (fun _ => aid _)).pull (p i)) =
      P.columns (X ()) p
    simp
  | pair s t h g =>
    let l a := X (.inl a)
    let r a := X (.inr a)
    cases k with
    | inl k =>
      have e (i) : P.boxColumn (s.pair t) X i (.inl k) (p i) =
          (tRight ((t.eval r).rep i)).columns (P.boxColumn s l i k (p i)) :=
        Shape.tRightColumns_pull (P.boxRep s l i).hom (P.boxRep t r i).hom_monic
          (s.column (fun a => (l a).rep i) k (p i))
      change _ = (tRight (t.eval r)).columns (s.column l k (P.columns (l k) p))
      rw [funext e, ← h l k p]
      exact P.columns_tRight (s.eval l) (t.eval r) _
    | inr k =>
      have e (i) : P.boxColumn (s.pair t) X i (.inr k) (p i) =
          (tLeft ((s.eval l).rep i)).columns (P.boxColumn t r i k (p i)) :=
        Shape.tLeftColumns_pull (P.boxRep t r i).hom (P.boxRep s l i).hom_monic
          (t.column (fun a => (r a).rep i) k (p i))
      change _ = (tLeft (s.eval l)).columns (t.column r k (P.columns (r k) p))
      rw [funext e, ← g r k p]
      exact P.columns_tLeft (s.eval l) (t.eval r) _

end OAI.NumberTheory.Langlands.ULPlan
