module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
public import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.AF.FormGenerates.WireExt

/-! # Linearity of the jet functor -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R}
  {S T : HStage R W} {close : Bool}

local notation "S₀" => S.F.seq S.H.objT
local notation "T₀" => T.F.seq T.H.objT

/-- An AddMap intertwining the wires with a coefficient acts on
scalars as expected. -/
theorem coeff_scalar {J : AddMap S.H T.H} {D : T.H.Bundle}
    (gen : S.F.FormGenerates close) (q : S.CoeffComp T D J)
    (hq : ∀ X, (q.app X).IsIso)
    (a : Mor (tUnit W.N) (tUnit W.N)) (A : S.H.C) :
    J.c.map (tScalar ((S₀).mapUnit a) A) =
      tScalar ((T₀).mapUnit a) (J.c A) := by
  let u := (S₀).mapUnit a
  let v := (T₀).mapUnit a
  let f : AT J.c J.c := {
    app A := J.c.map (tScalar u A)
    natural := by
      intros
      rw [← AF.map_seq, ← AF.map_seq, tScalar_nat]
  }
  let g : AT J.c J.c := {
    app A := tScalar v (J.c A)
    natural := fun _ => (tScalar_nat ..).symm
  }
  suffices f = g from congrArg (·.app A) this
  refine gen.at_ext J J (fun X => ?_)
  apply (T.H.obj.map_isIso (hq X)).cancel_right.mp
  let e : Mor (J.c ((S₀) X)) ((T₀) X ⊗ₒ D.obj) := T.H.obj.map (q.app X)
  change J.c.map (tScalar ((S₀).mapUnit a) ((S₀) X)) ≫ₐ e =
    tScalar ((T₀).mapUnit a) _ ≫ₐ e
  rw [tScalar_nat _ e, tScalar_tensor_left, ← (S₀).map_tScalar, ← (T₀).map_tScalar]
  exact q.natural _

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
  {w : ℝ} {a b : Profile G}

/-- The jet functor on coherents transports scalar actions. -/
theorem HasJet.scalar (h : S.HasJet T l s w a b) (hs : S.Valid close)
    (x : Mor (tUnit W.N) (tUnit W.N)) (A : S.H.C) :
    (S.jet T l s w a b).c.map (tScalar ((S₀).mapUnit x) A) =
      tScalar ((T₀).mapUnit x) ((S.jet T l s w a b).c A) :=
  coeff_scalar hs.generates _ h.valid.base x A

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
