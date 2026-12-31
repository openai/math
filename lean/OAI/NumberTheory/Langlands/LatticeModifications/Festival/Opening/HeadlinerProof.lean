module

public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.FestivalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Sound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.PhysSlot

/-! Create a headliner from a joint production (will instantiate by P1). -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith Mixed Reel

@[expose] def Opening : Prop :=
  ∀ [HaveSun] (B : Base) [B.Valid] (P : PlaceTower),
    ∃ (q : BX.Physical B P) (s : Spindle B.R) (d : Flow B s) (a : Archive B),
      q.Valid ∧ s.Valid B.pal Set.univ 1 ∧ d.Good P ∧ a.Valid ∧
      Marking.Joint (a.marking ⊔ (d.marking P ⊔ q.marking))

theorem Opening.headlinerAPI [TunerAPI] [FestivalAPI] [Digit.ShellAPI]
    [BoxBranchAPI] (h : Opening) : HeadlinerAPI where
  present B _ _ P := by
    obtain ⟨q,s,d,a,hq,hs,hd,ha,hj⟩ := h B P
    let f := q.screen.festival q.lift
    have := hq.lift
    refine ⟨q.kit,q.atlas,f, {
      lift := hq.lift, screen := hq.screen, rate := hq.rate, slot := hq.screenAt
      ready p _ := FestivalAPI.ready q.lift hq.screen hq.rate (Set.mem_univ _)
      tickets := ?_ }⟩
    exact ⟨s, d, d.marking P ⊔ q.marking, a, hs, hd, ha,
      le_sup_left, le_sup_right, hd.sound.sup hq.sound, hj.mono le_sup_right, hj⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
