module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spectator
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFExact

/-!
# Spectator through jets
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S : HStage R W)

theorem rk_wire (X : W.N) :
    S.H.rk (S.F.bundle X).obj = R.rk (W.ofN X).obj :=
  ((S.realize.rank_eq _).symm.trans
    (R.rank_iso (S.realize.fiber.app (S.F.bundle X).obj)).symm).trans
      (R.rk_iso (S.realize.ciso X))

variable {S} {T : HStage R W} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {l : t.Label G} {s : Sample P G} {w : ℝ} {a b : Profile G}

theorem HasJet.rk (h : S.HasJet T l s w a b) (X : S.H.C) :
    T.H.rk ((S.jet T l s w a b).c X) = t.mult * (b.mass - a.mass) * S.H.rk X :=
  (T.H.rank_iso ((S.jet T l s w a b).fiber.app X)).trans (h.valid.rank _)

theorem HasJet.probe (h : S.HasJet T l s w a b)
    {r : T.H.C → ℝ} {c : ℝ} (p : IsProbe r c) :
    IsProbe (fun X => r ((S.jet T l s w a b).c X)) (c * (t.mult * (b.mass - a.mass))) where
  read := p.read.precomp (S.jet T l s w a b).exactC.rightExact
  bundle X _ := by rw [p.bundle,h.rk,mul_assoc c]

theorem JetLaws.jet_spectator [IntervalAPI] (h : S.JetLaws T l s)
    (vs : S.Valid) (ok : (T.slots l).GOK w a b)
    {r : T.H.C → ℝ} (read : IsReading r) (spec : Spectator r) :
    Spectator (fun X => r ((S.jet T l s w a b).c X)) := by
  apply ((h.hasJet ok).probe (spec.probe read)).spectator vs.generates
  intro X Y
  obtain ⟨i⟩ := h.spectator ok Y
  let F := (S.jet T l s w a b).c
  have iso := (F.iso (tBraid X (S.F.bundle Y).obj)).trans (i.app X)
  refine (read.iso iso).trans ?_
  change r ((T.F.bundle Y).obj ⊗ₒ F X) = r (F X) * S.H.rk (S.F.bundle Y).obj
  rw [spec.left read, T.rk_wire, S.rk_wire,mul_comm]

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
