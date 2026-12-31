module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.ColumnLift
import OAI.NumberTheory.Langlands.Covers

/-! # Realization of lifted grades -/

public section

namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace FundamentalCurve
open ArithmeticIntersections Arith

section
variable {R S : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G]

theorem Slots.covers_inc {M : Slots R G} {N : Slots S G} {w a b a' b'}
    {F : AF R.C S.C}
    {i : Mor (F (M.slot w b).obj) (N.slot w b').obj}
    {j : Mor (F (M.slot w a).obj) (N.slot w a').obj}
    (hf : F.Exact) (h : F.Covers i j (M.res w b a) (N.res w b' a')) :
    F.Covers (N.induce w a' b' (F.map (M.inc w a b) ≫ₐ i)) i
      (M.inc w a b) (N.inc w a' b') := by
  obtain ⟨p,hp⟩ := h.kernel hf (N.inc_monic ..) (N.inc_exact _ _ _)
  change F.Covers p i (M.inc w a b) _ at hp
  rw [hp.eq]
  suffices N.induce w a' b' (p ≫ₐ N.inc w a' b') = p by rwa [this]
  apply (N.inc_monic ..).cancel.mp
  exact N.induce_inc _ (by rw [Mor.seq_assoc,N.inc_res,Mor.seq_zero])
end

namespace HStage.HasSlots
variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}

variable (h : S.HasSlots l) {w v : ℝ} {a b a' b' : Profile G}
include h

theorem covers_inc (hg : (S.slots l).GOK w a b) :
    S.realize.c.Covers (S.realizeGrade l w a b) (S.realizeSlot l w b)
      ((S.slots l).inc w a b) (l.slots.inc w a b) :=
  Slots.covers_inc S.realize.exactC (h.covers_res hg)

theorem realizeGrade_iso (hg : (S.slots l).GOK w a b) :
    (S.realizeGrade l w a b).IsIso :=
  (h.covers_inc hg).src

theorem covers_grad (ha : l.HasSlots) {p} (hp : p ∈ t.uses)
    (hg : (S.slots l).GOK w a b) (le : w ≤ v) :
    S.realize.c.Covers (S.realizeGrade l w a b) (S.realizeGrade l v a b)
      ((S.slots l).grad p w v a b) (l.slots.grad p w v a b) := by
  refine AF.Covers.of_post ?_ (h.covers_inc (h.valid.gmono hg le)) (l.slots.inc_monic ..)
  rw [h.valid.grad_inc hp hg le, ha.valid.grad_inc hp (S.gok_ambient l hg) le]
  exact (h.covers_inc hg).seq (h.covers_rad hg.right hp le)

theorem covers_gres (ha : l.HasSlots)
    (hg : (S.slots l).GOK w a b) (hg' : (S.slots l).GOK w a' b') (x : a' ≤ a) (y : b' ≤ b) :
    S.realize.c.Covers (S.realizeGrade l w a b) (S.realizeGrade l w a' b')
      ((S.slots l).gres w a b a' b') (l.slots.gres w a b a' b') := by
  refine AF.Covers.of_post ?_ (h.covers_inc hg') (l.slots.inc_monic ..)
  rw [h.valid.gres_inc hg hg' x y, ha.valid.gres_inc (S.gok_ambient l hg)
    (S.gok_ambient l hg') x y]
  exact (h.covers_inc hg).seq (h.covers_res ⟨hg'.right,hg.right,y⟩)

end HStage.HasSlots
end FundamentalCurve
end OAI.NumberTheory.Langlands
