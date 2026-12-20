module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Hyperplane
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.FiniteIntersection

/-!
# Cutting cycles to points

Formula for classes of cycles sliced to points, e.g. normalization
of trace in projective space.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

variable {k E : Type} [Field k] [Field E]

namespace Coh

variable (H : Coh.{u} k E)

structure Cut (c : H.C1) (t : H.Trace) : Prop where
  multicut {X} (hx : SP X) {x : X.X} {L} {b} (m : MultiCut x L b)
      (d : ℕ) (hd : d = cod X x + b) :
    H.prime c X x * H.cTotal c X L ^ b = H.totalCycle c X d (X.fundamental d m.I)
  trace_multicut {X} (hx : SP X) {x : X.X} {L} {b} (m : MultiCut x L b) :
    t X (H.prime c X x * H.cTotal c X L ^ b) = m.degree
  trace_projective (d : ℕ) :
    t (P k (Fin (d+1))) (H.cTotal c _ (O1 k _) ^ d) = 1
  prime_same {X} (hx : SP X) {x y : X.X}
      (h : y ∈ connectedComponent x)
      (cx : IsClosed ({x} : Set X.X)) (cy : IsClosed ({y} : Set X.X)) :
    H.prime c X x = H.prime c X y

end Coh

class CutThm : Prop where
  cut {k E : Type} [Field k] [IsAlgClosed k] [Field E] [CharZero E]
      {H : Coh.{u} k E} {c : H.C1} {t : H.Trace} (h : H.Strong c t) :
    H.Cut c t

lemma Coh.Strong.cut [CutThm.{u}] [IsAlgClosed k] [CharZero E]
    {H : Coh.{u} k E} {c : H.C1} {t : H.Trace} (h : H.Strong c t) :
    H.Cut c t :=
  CutThm.cut h

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
