module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
public import OAI.NumberTheory.Langlands.Mover
public import OAI.CategoryTheory.Langlands.SwapRight

/-!
# Moving spectators out of jets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S T : HStage R W)
variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)
  (w : ℝ) (a b : Profile G)

/-- Correctness of a candidate mover. Requires naturality, isomorphism,
coherence, and comparison on wires. -/
structure MoverValid (m : (S.jet T l s w a b).Mover S.F T.F) : Prop extends m.Coh where
  base (X Y) :
    m.app (S.H.obj (S.F X)) Y ≫ₐ S.jetBase T l s w a b X ⊗ₐ aid _ =
      (S.jet T l s w a b).c.map (S.H.obj.map (S.F.mul X Y).hom) ≫ₐ
        S.jetBase T l s w a b (X ⊗ₒ Y) ≫ₐ
        T.H.obj.map (T.F.mul X Y).inv ⊗ₐ aid _ ≫ₐ
        (tSwapRight _ _ _).hom

/-- Existence of spectator comparison. -/
def HasMover : Prop :=
  ∃ m, S.MoverValid T l s w a b m

/-- Deterministic choice. -/
@[no_expose] def jetMover : (S.jet T l s w a b).Mover S.F T.F :=
  open Classical in
  if h : S.HasMover T l s w a b then h.choose else ⟨fun _ _ => 0⟩

variable {S T l s w a b}

theorem HasMover.valid (h : S.HasMover T l s w a b) :
    S.MoverValid T l s w a b (S.jetMover T l s w a b) := by
  rw [jetMover, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
