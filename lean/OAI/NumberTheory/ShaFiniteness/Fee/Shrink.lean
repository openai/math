module
public import OAI.NumberTheory.ShaFiniteness.Fee.Good

/-!
# Stability of shrinkage under commuting actions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

variable {D : Script} (C : Cabinet D) (s : C.menu) (p : Fee.Probe D)

theorem sends_shrink {T : D.Bop} (h : T.Rat) (hc : ∀ E ∈ p.extra, Commute T E) {u}
    (k : ((C.slot s).hot u T).Sends ((C.slot s).base u) ((C.slot s).base u)) :
    ((C.slot s).hot u T).Sends (C.shrink s p u) (C.shrink s p u) := by
  intro x hx
  rw [C.mem_shrink] at hx ⊢
  refine ⟨k hx.1,fun E hE => ?_⟩
  have e := (p.okExtra E hE).rat
  rw [← Tower.Hom.mul_apply, ← (C.slot s).hot_mul e h,
    ← (hc E hE).eq, (C.slot s).hot_mul h e, Tower.Hom.mul_apply]
  exact k (hx.2 E hE)

theorem sends_lift {T : D.R} (h : T.Good D.n) (u) :
    ((C.slot s).hot u (D.lift T)).Sends ((C.slot s).base u) ((C.slot s).base u) :=
  (C.full s).base_maps (D.rat_lift h.rat) u ((D.good_lift h).integralAt _) (D.blockConst_lift T _)

theorem integral_shrunk {T : D.R} (h : T.Good D.n) (hc : ∀ E ∈ p.extra, Commute (D.lift T) E)
    (w w') (k : w + T.cost D.n ≤ w') :
    (C.shrunk s p w).Integral (C.shrunk s p w') ((C.slot s).vert T) := by
  have hi : ((C.slot s).can w).Integral ((C.slot s).can w') ((C.slot s).act (D.lift T)) :=
    (C.full s).integral h w w' k
  refine hi.modify _ _ _ _ ?_
  intro u
  rw [((C.slot s).sync (D.rat_lift h.rat) w w' u).hot]
  exact C.sends_shrink s p (D.rat_lift h.rat) hc (C.sends_lift s h u)

end OAI.NumberTheory.ShaFiniteness.Cabinet
