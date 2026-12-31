module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Crate

/-! # Widening at live payments -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


theorem widen (s : x.P.Healthy) (b : x.edict.Basic)
    {p q : Supply.Col → ℚ} {u} (h : x.edict.head.live p u)
    (k : p ≤ q) (f : x.F.supports (q - p)) :
    x.edict.head.live q u := by
  by_cases e : q = p
  · rwa [e]
  have v : x.edict.head.live (q - p) 0 := s.live_hor f (sub_nonneg.mpr k) (sub_ne_zero.mpr e)
  have a := b.heading.live_add v h
  rwa [zero_add,sub_add_cancel] at a
theorem margin_live (s : x.P.Healthy) (b : x.edict.Basic)
    (hc : 0 ≤ c) (hH : 0 ≤ x.H) {e}
    (m : Margin x c e) :
    x.edict.head.Live e := by
  refine widen s b m (sub_le_self _ ?_) ?_
  · exact fun i => mul_nonneg hc (x.F.extend_nonneg hH i)
  rw [sub_sub_cancel]
  intro i hi
  simp [x.F.supports_extend _ i hi]

theorem sunlit_of (s : (active x y j).P.Healthy)
    (b : (active x y j).edict.Basic)
    (hc : 0 ≤ c) (hH : 0 ≤ (active x y j).H)
    (a : TripLog w x y c j d) :
    (active x y j).edict.head.Live (localSheet a).tag :=
  margin_live s b hc hH (by cases j <;> exact a.ok)

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
